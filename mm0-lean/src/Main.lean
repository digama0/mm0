import MM0.Driver.Compile
import MM0.Server.Main

def main : List String → IO UInt32
  | "compile" :: args => MM0.Compiler.compile args
  | "server" :: _ => MM0.Server.main
  | _ => do
    IO.eprintln MM0.Compiler.usage
    return 1
