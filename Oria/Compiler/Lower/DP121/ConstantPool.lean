module

public import Oria.IR.DP121.Program
import Std.Data.TreeSet.Basic

namespace Oria.Lower.DP121.ConstantPool

open Oria.Target.DP121

private abbrev Definition := (k : FunctionKind) × FunctionDef k
private abbrev Pool := Std.TreeSet Int32
private abbrev M := StateT Pool (Except Diagnostic)

private def readWord (objective : Oria.Command.Objective) (s : Score) : M Unit := do
  if let .pooled value := s.holder then
    unless s.objective == objective do throw (.invalidCommandName s.objective.token.text)
    modify (·.insert value)

private def writable (s : Score) : M Unit := do
  if let .pooled _ := s.holder then throw (.immutableScoreTarget s.holder.text)

private def visit {m : Mode} (objective : Oria.Command.Objective) : Command m → M Unit
  | .scoreboard op => match op with
    | .get s => readWord objective s
    | .operation dst op src => do
      writable dst
      if op == .swap then writable src
      readWord objective src
    | .set s _ | .add s .. | .remove s .. => writable s
    | .objectiveAdd _ => pure ()
  | .when _ c body => do
    match c with
    | .matches s _ => readWord objective s
    | .compare l _ r => readWord objective l; readWord objective r
    visit objective body
  | .store _ target body => do
    if let .score s := target then writable s
    visit objective body
  | .returnRun body => visit objective body
  | _ => pure ()

private def scan (objective : Oria.Command.Objective) {k : FunctionKind} : FunctionBody k → M Unit
  | .plain commands => commands.forM (visit objective)
  | .macro lines => lines.forM fun
    | .static c => visit objective c
    | .macro l => visit objective l.command

private def scanAll (objective : Oria.Command.Objective) (defs : Array Definition) : M Unit := do
  for d in defs do scan objective d.2.body

/-- Install just the literal score operands used by surviving plain, macro and task
functions. The sorted seeds run after objective creation and before any load callback. -/
public def install (objective : Oria.Command.Objective) (load : Datapack.FunctionId)
    (defs : Array ((k : FunctionKind) × FunctionDef k)) : Except Diagnostic (Array ((k : FunctionKind) × FunctionDef k)) := do
  let (_, used) ← (scanAll objective defs).run ({} : Pool)
  if used.isEmpty then return defs
  let seeds : List (Command .plain) := used.toList.map fun v => .scoreboard (.set ⟨.pooled v, objective⟩ v)
  defs.mapM fun (packed : Definition) => match packed with
    | ⟨.plain, d⟩ => do
      unless d.ref.id.resourceNamespace == load.resourceNamespace && d.ref.id.path == load.path do return ⟨.plain,d⟩
      let .plain lines := d.body
      let some i := lines.findIdx? (fun | .scoreboard (.objectiveAdd obj) => obj == objective | _ => false)
        | throw (.unsupportedMachineLowering `load)
      return ⟨.plain, {d with body := .plain (lines.extract 0 (i+1) ++ seeds.toArray ++ lines.extract (i+1) lines.size)}⟩
    | d => pure d

end Oria.Lower.DP121.ConstantPool
