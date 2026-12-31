#!/usr/bin/env python3
"""Integration tests for the LSP servers of all MM0 implementations.

An implementation is tested if its usage message lists a `server` command, and
skipped otherwise, so that a new server is tested without changing this file.

The servers expose different capabilities and some different response shapes.
These tests therefore check each server independently, then compare only the
behavior they currently share with mm0-rs: diagnostics for a valid document, the
error after an edit, and the declaration names, kinds, and selection ranges returned by documentSymbol.
"""

from __future__ import annotations

import json
import os
import queue
import re
import subprocess
import threading
import time
import unittest


# The other implementations are compared to the first one.
IMPLEMENTATIONS = {
    "rust": os.environ.get("MM0_RS", "mm0-rs"),
    "haskell": os.environ.get("MM0_HS", "mm0-hs"),
    "lean": os.environ.get("MM0_LEAN", "mm0-lean"),
}
REFERENCE = next(iter(IMPLEMENTATIONS))
DOCUMENT_URI = "file:///tmp/mm0-lsp-parity.mm1"
DOCUMENT = """strict provable sort wff;
term A: wff;
def B: wff = $ A $;
"""
# Replaces the `A` in the definition with a term that does not exist.
EDIT = {
    "range": {"start": {"line": 2, "character": 15}, "end": {"line": 2, "character": 16}},
    "text": "C",
}
TIMEOUT = 15


class LspClient:
    """A small stdio LSP client which also answers server-to-client requests."""

    def __init__(self, name: str, executable: str) -> None:
        self.name = name
        self.messages: queue.Queue = queue.Queue()
        self.notifications = []
        self.stderr = []
        self.process = subprocess.Popen(
            [executable, "server"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            bufsize=0,
        )
        self.reader = threading.Thread(target=self._read_messages, daemon=True)
        self.error_reader = threading.Thread(target=self._read_stderr, daemon=True)
        self.reader.start()
        self.error_reader.start()

    def _read_messages(self) -> None:
        try:
            while True:
                headers = {}
                while True:
                    line = self.process.stdout.readline()
                    if not line:
                        return
                    if line in (b"\r\n", b"\n"):
                        break
                    key, value = line.decode("ascii").split(":", 1)
                    headers[key.lower()] = value.strip()
                length = int(headers["content-length"])
                chunks = []
                remaining = length
                while remaining:
                    chunk = self.process.stdout.read(remaining)
                    if not chunk:
                        raise RuntimeError("unexpected EOF in LSP message")
                    chunks.append(chunk)
                    remaining -= len(chunk)
                self.messages.put(json.loads(b"".join(chunks)))
        except Exception as error:  # surfaced by wait_for with the server name
            self.messages.put({"_reader_error": str(error)})

    def _read_stderr(self) -> None:
        for line in self.process.stderr:
            self.stderr.append(line.decode(errors="replace"))

    def send(self, message) -> None:
        body = json.dumps(message, separators=(",", ":")).encode()
        header = b"Content-Length: " + str(len(body)).encode() + b"\r\n\r\n"
        self.process.stdin.write(header + body)
        self.process.stdin.flush()

    def _handle_server_message(self, message) -> None:
        if "method" in message and "id" in message:
            # Rust asks for configuration and dynamic registration during
            # startup.  Haskell asks for completion registration.  Answer both
            # so neither implementation is left waiting for a client reply.
            result = [None] if message["method"] == "workspace/configuration" else None
            self.send({"jsonrpc": "2.0", "id": message["id"], "result": result})
        elif "method" in message:
            self.notifications.append(message)

    def wait_for(self, predicate, timeout: int = TIMEOUT):
        deadline = time.monotonic() + timeout
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise AssertionError(
                    f"{self.name}: timed out waiting for LSP message; "
                    f"notifications={self.notifications!r}; stderr={self.stderr!r}"
                )
            try:
                message = self.messages.get(timeout=remaining)
            except queue.Empty:
                continue
            if "_reader_error" in message:
                raise AssertionError(f"{self.name}: {message['_reader_error']}")
            self._handle_server_message(message)
            if predicate(message):
                return message

    def request(self, request_id, method: str, params):
        self.send(
            {"jsonrpc": "2.0", "id": request_id, "method": method, "params": params}
        )
        return self.wait_for(
            lambda message: message.get("id") == request_id
            and ("result" in message or "error" in message)
        )

    def notify(self, method: str, params) -> None:
        self.send({"jsonrpc": "2.0", "method": method, "params": params})

    def shutdown(self) -> None:
        response = self.request(99, "shutdown", None)
        if "error" in response:
            raise AssertionError(f"{self.name}: shutdown failed: {response['error']!r}")
        self.notify("exit", None)
        self.process.wait(timeout=TIMEOUT)
        if self.process.returncode != 0:
            raise AssertionError(
                f"{self.name}: server exited with {self.process.returncode}; "
                f"stderr={self.stderr!r}"
            )

    def kill(self) -> None:
        if self.process.poll() is None:
            self.process.kill()
            self.process.wait()
        for stream in (self.process.stdin, self.process.stdout, self.process.stderr):
            if stream is not None:
                stream.close()


def has_server(executable: str) -> bool:
    usage = subprocess.run(
        [executable, "--help"], capture_output=True, text=True, timeout=TIMEOUT
    )
    return bool(re.search(r"^\s*(\S+ )?server\b", usage.stdout + usage.stderr, re.M))


def run_session(executable: str):
    client = LspClient(executable, executable)
    try:
        initialized = client.request(
            1,
            "initialize",
            {"processId": None, "rootUri": None, "capabilities": {}},
        )
        if "error" in initialized:
            raise AssertionError(f"initialize failed: {initialized['error']!r}")
        client.notify("initialized", {})
        client.notify(
            "textDocument/didOpen",
            {
                "textDocument": {
                    "uri": DOCUMENT_URI,
                    "languageId": "metamath-zero",
                    "version": 1,
                    "text": DOCUMENT,
                }
            },
        )
        diagnostics = client.wait_for(
            lambda message: message.get("method") == "textDocument/publishDiagnostics"
            and message.get("params", {}).get("uri") == DOCUMENT_URI
        )
        symbols = client.request(
            10, "textDocument/documentSymbol", {"textDocument": {"uri": DOCUMENT_URI}}
        )
        if "error" in symbols:
            raise AssertionError(f"documentSymbol failed: {symbols['error']!r}")
        client.notify(
            "textDocument/didChange",
            {
                "textDocument": {"uri": DOCUMENT_URI, "version": 2},
                "contentChanges": [EDIT],
            },
        )
        edited = client.wait_for(
            lambda message: message.get("method") == "textDocument/publishDiagnostics"
            and message.get("params", {}).get("uri") == DOCUMENT_URI
            and message["params"].get("version") == 2
        )
        client.shutdown()
        return {
            "initialize": initialized,
            "diagnostics": diagnostics,
            "symbols": symbols,
            "edited": edited,
        }
    finally:
        client.kill()


def position_tuple(position):
    return position["line"], position["character"]


def range_tuple(value):
    return position_tuple(value["start"]), position_tuple(value["end"])


def symbol_projection(session):
    return sorted(
        (
            symbol["name"],
            symbol["kind"],
            range_tuple(symbol["selectionRange"]),
        )
        for symbol in session["symbols"]["result"]
    )


def diagnostics_projection(session):
    params = session["diagnostics"]["params"]
    return params["uri"], params.get("version"), params["diagnostics"]


def edited_projection(session):
    """The errors after an edit, without the name of the server that is in each of them."""
    return [
        (range_tuple(error["range"]), error["severity"], error["message"])
        for error in session["edited"]["params"]["diagnostics"]
    ]


class LspIntegrationTests(unittest.TestCase):
    """The tests for each implementation are added below."""

    sessions: dict = {}

    def session(self, name: str):
        """The results of a session with a server, which is only started once."""
        if name not in self.sessions:
            executable = IMPLEMENTATIONS[name]
            if not has_server(executable):
                self.skipTest(f"{name} does not have a language server")
            self.sessions[name] = run_session(executable)
        return self.sessions[name]

    def check_server(self, name: str) -> None:
        session = self.session(name)
        capabilities = session["initialize"]["result"]["capabilities"]
        for provider in (
            "completionProvider",
            "definitionProvider",
            "documentSymbolProvider",
            "hoverProvider",
        ):
            self.assertIn(provider, capabilities)
        sync = capabilities["textDocumentSync"]
        if isinstance(sync, dict):
            self.assertEqual(2, sync["change"])
        else:
            self.assertEqual(2, sync)
        self.assertEqual([], session["diagnostics"]["params"]["diagnostics"])
        self.assertEqual(
            [("A", 9), ("B", 9), ("wff", 5)],
            sorted((name, kind) for name, kind, _ in symbol_projection(session)),
        )
        self.assertEqual(1, len(edited_projection(session)))

    def check_parity(self, name: str) -> None:
        session = self.session(name)
        reference = self.session(REFERENCE)
        for projection in (diagnostics_projection, symbol_projection, edited_projection):
            self.assertEqual(projection(reference), projection(session))

    def test_reference(self) -> None:
        self.assertTrue(has_server(IMPLEMENTATIONS[REFERENCE]))


def add_tests() -> None:
    for name in IMPLEMENTATIONS:
        setattr(
            LspIntegrationTests, f"test_{name}_lsp", lambda self, name=name: self.check_server(name)
        )
        if name != REFERENCE:
            setattr(
                LspIntegrationTests,
                f"test_{REFERENCE}_{name}_parity",
                lambda self, name=name: self.check_parity(name),
            )


add_tests()

if __name__ == "__main__":
    unittest.main(verbosity=2)
