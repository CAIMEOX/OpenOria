module

public import Oria
import Oria.Datapack
meta import Oria
meta import Oria.Datapack

namespace Oria.Proofs.Inline

open Oria.Std Oria.Datapack

private def points : Command.Objective := "inline.results"

@[value_type]
public structure Pair where
  left : Int32
  right : Int32
  deriving Oria.Object

@[mcfunction]
private def quotient (mode divisor : Val Int32) (pair : Val Pair) : Prog .failure Int32 := do
  if mode == 1 || (mode == 2 && pair.left < pair.right) then pair.right / divisor
  else pair.left / divisor

private structure Inputs where
  values : Array Int32
  deriving Nbt.Repr

private def inputs : Nbt.Global Inputs := Nbt.Global.init "values" (.key "inputs") ⟨#[1, 9, 15]⟩

@[mcfunction]
private def readInput (index : Val Int32) := Nbt.readI32 inputs (Inputs.Nbt.values.at index)

@[mcfunction]
private def sum : Val Int32 → Prog .pure Int32 :=
  Prog.fix fun loop n => do
    if n <= 0 then return 0
    let smaller ← loop (n - 1)
    return n + smaller

@[mcfunction]
private def wait (n : Val Int32) : Prog .suspension Int32 := do
  Task.yield
  return n + 1

@[mcfunction]
private def dynamic := show Prog _ Unit from do
  let mode ← readInput.call 0
  let divisor ← (readInput.call mode).getD 0
  let pair ← Pair.mk 9 15
  let result ← (quotient.call mode divisor pair).getD (mode + 100)
  let total ← sum.call mode
  Scoreboard.set (.named "#finish") points (result + total)

@[mcfunction]
private def knownInputs := show Prog _ Unit from do
  let pair ← Pair.mk 9 15
  let right ← (quotient.call 1 3 pair).getD (-1)
  Scoreboard.set (.named "#right") points right
  let left ← (quotient.call 0 3 pair).getD (-1)
  Scoreboard.set (.named "#left") points left
  let zero ← (quotient.call 2 0 pair).getD 42
  Scoreboard.set (.named "#recovered") points zero

@[mcfunction]
private def taskBody := show Prog _ Unit from do
  let n ← wait.call 5
  Scoreboard.set (.named "#resumed") points n

private def specimen : Spec := build {ns := "inline_test", registerBudget := 12} do
  global inputs
  entry "dynamic" dynamic.ref
  entry "known" knownInputs.ref
  task "suspend" taskBody.ref

private def sourceName {sig : Signature} (ref : IR.DeclRef sig) : Lean.Name :=
  let .named name := ref.key
  name

open Lean Elab Command in
run_cmd do
  let (artifact, report) ← match compileWithReport (← getEnv) specimen with
    | .ok result => pure result
    | .error diagnostic => throwError m!"{diagnostic}"
  let files {sig} (ref : IR.DeclRef sig) :=
    (report.sources.find? (·.source == sourceName ref)).map (·.files)
  unless files quotient.ref == some 0 && files readInput.ref == some 0 do
    throwError "The synchronous callees still own files"
  unless (files sum.ref).getD 0 > 0 && (files wait.ref).getD 0 > 0 do
    throwError "The recursive and suspending callees must remain addressable"
  let commands := artifact.files.toList.flatMap (fun f => f.contents.splitOn "\n")
  for (name, value) in [("#right", "5"), ("#left", "3"), ("#recovered", "42")] do
    unless commands.any (·.endsWith s!"scoreboard players set {name} inline.results {value}") do
      throwError m!"Unexpected command for {name}"
  unless (commands.filter (·.contains "#finish inline.results")).length == 1 do
    throwError "The dynamic success and failure paths must share the final write"

end Oria.Proofs.Inline
