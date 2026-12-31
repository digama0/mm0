**Test files for mm0 and mmu**

This folder holds various tests for MM0, MM1, MMU, and MMB.

* `mm0_mmu/{pass, fail}`: Integration tests for MM0 + MMU that should pass or fail.
* `mm1/pass`: MM1 files that should elaborate successfully.
* `lsp`: LSP integration tests for every implementation that has a `server`
  command, including a check that diagnostics and document symbols are the same
  as in `mm0-rs`. Set
  `MM0_RS`, `MM0_HS` and `MM0_LEAN` to the binaries to test, or put them on
  `PATH`.
* `run-examples.sh`: checks that `mm0-rs`, `mm0-hs` and `mm0-lean` accept or
  reject the same files in `examples/`, and print the same messages. Run
  `just test-examples` from the repository root, or give it some files to check
  only those. `JOBS` is the number of files to check at the same time.
* `parity.sh`: the comparison of the compilers, used by both scripts.
* `mmb/{run, fail, fail-index, pass}`: MMB binaries, grouped by the verdict
  each verifier is expected to reach.
* `spec-x86`: Differential tests of the `x86.mm0` instruction decoder against
  real hardware; see `spec-x86/README.md`.

Run everything with `./run-tests.sh`.

### Comparing mm0-rs, mm0-hs and mm0-lean

Every test in `mm0_mmu/` and `mm1/`, and every example, is run with all
three compilers. They have to exit with the same status as `mm0-rs` and print the
same messages; otherwise the differences are shown and the test fails. Set
`COMPILERS` to leave some out, for example `COMPILERS="rs hs"`. Only the order of the
`elab` and `elabbed` lines is ignored, because files are elaborated in parallel.

| result | meaning                                              |
| ------ | ---------------------------------------------------- |
| ✅     | the expected result in all of them, with the same messages  |
| ⚠️     | all of them reject a file in `run/` or `examples/`, where no result is expected, with the same messages |
| ❌     | rs accepts it and another one does not, the messages are different, or the result is not the expected one |
| 🟡     | rs rejects it, and another one accepts it            |

`mm0-hs` does not implement the MMC compiler, and `mm0-lean` only implements a small part of
it, so some of the examples that compile MMC programs are reported as ❌: `hello_mmc.mm1` in
`mm0-hs`, and `verifier.mm1` in both.

### The mmb groups

A group is a combination of verdicts, not a severity. Two verifiers look at
these files and they do not always agree, which is the point of the split:

| group         | mm0-c            | mm0-js         |
| ------------- | ---------------- | -------------- |
| `run/`        | either, with its `.mm0` | not run |
| `fail/`       | rejects          | rejects        |
| `fail-index/` | **accepts**      | rejects        |
| `pass/`       | accepts          | accepts        |

`fail-index/` is where they part company. The MMB index -- names, notation,
variable names -- is advisory: nothing in it affects verification, so a
verifier is entitled to ignore it however broken it is, and mm0-c does. Those
files verify and are still not *readable*, which only a tool that reads them
can say. `pass/no_index` is the control: having no index at all is valid, and
must not be confused with having one that is broken.

Everything outside `run/` was cut from a compiled library by
`mmb/mutate.py`, which documents what each mutation breaks and can check that
the checked-in files still match its recipe (`./mutate.py --check`).

### What has to be on your path

    mm0-rs, mm0-hs, mm0-lean                                # mm0_mmu/, mm1/, lsp/
    mm0-c        gcc mm0-c/main.c -O2 -Wall -o mm0-c        # mm0_mmu/, mmb/run
    mm0-c-np     gcc mm0-c/main.c -O2 -Wall -DNO_PARSER \
                     -o mm0-c-np                            # the other mmb groups

plus a built mm0-js (`cd mm0-js && npm ci && npx tsc`) for the mm0-js column.

`mm0-c-np` is a second build rather than a flag because `NO_PARSER` is a
compile-time stub for `parse_until`, the `.mm0` interface check. The mutant
groups have no `.mm0` companion to check against, so under an ordinary build
every one of them fails in the parser before mm0-c ever reads the `.mmb` --
and a group that fails for that reason passes its test while proving nothing.
