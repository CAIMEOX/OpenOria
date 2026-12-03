module

import Oria.Datapack.Export
import Lean.Util.Path

public def main (args : List String) : IO UInt32 := do
  let usage := "usage: oria-export <module> <directory> [--zip | --report] [--spec name] [--register-budget n]"
  let m :: d :: options := args | throw (.userError usage)
  let (mode, rest) ← match options with
    | "--zip" :: rest => pure (Oria.Datapack.ExportMode.zip (← Oria.Datapack.ZipCompression.configured), rest)
    | "--report" :: rest => pure (.report, rest)
    | rest => pure (.directory, rest)
  let (spec, rest) := match rest with
    | "--spec" :: n :: rest => (some n.toName, rest)
    | rest => (none, rest)
  let budget ← match rest with
    | [] => pure none
    | ["--register-budget", b] => match b.toNat? with
      | some n => pure (some n)
      | none => throw (.userError "expected a natural register budget")
    | _ => throw (.userError usage)
  Lean.initSearchPath (← Lean.findSysroot)
  Oria.Datapack.exportModule m.toName d mode spec budget
  return 0
