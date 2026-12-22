import ShantiDraconis
def main (args : List String) : IO UInt32 := do
  let result ← IO.Process.output {cmd := "python3", args := #["orchestrator.py"] ++ args.toArray}
  IO.print result.stdout
  IO.eprint result.stderr
  return result.exitCode
