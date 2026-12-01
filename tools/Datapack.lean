module

import Oria.Datapack.Export
import Lean.Util.Path

public def main (args : List String) : IO UInt32 := do
  let (moduleName, destination, zip) ← match args with
    | [m, d] => pure (m, d, none)
    | [m, d, "--zip"] => pure (m, d, some (← Oria.Datapack.ZipCompression.configured))
    | _ => throw (.userError "usage: oria-export <module> <managed-output-directory> [--zip]")
  Lean.initSearchPath (← Lean.findSysroot)
  Oria.Datapack.exportModule moduleName.toName destination zip
  return 0
