module

public import Oria
public import Oria.Datapack
meta import Oria
meta import Oria.Datapack

namespace Oria.Proofs.Fixtures.SnapshotOptimization

open Oria.Std Oria.Std.Command.Arg Oria.Datapack

private structure Needle where
  name : String
  deriving Nbt.Repr

private structure Row where
  name : String
  result : Int32
  deriving Nbt.Repr

private def needles : Nbt.Global (Array Needle) :=
  Nbt.Global.init "docs" (.key "needles") #[⟨"present"⟩, ⟨"missing"⟩]

private def rows : Nbt.Global (Array (Array Row)) :=
  Nbt.Global.init "docs" (.key "rows") #[#[⟨"present", 0⟩, ⟨"edited", 3⟩], #[⟨"edited", 3⟩]]

private def result : Nbt.Global Int32 := Nbt.Global.init "docs" (.key "result") (-100)
private def points : Command.Objective := "snapshot.index"

private def find (i : Val Int32) (needle : Val (Nbt.Snapshot Needle)) :=
  Nbt.getAt rows (Nbt.Access.root.at i)
    ⟨.matching (.dynamic (Nbt.asData needle)), [.key ⟨"result"⟩]⟩

@[mcfunction] private def matchIndex := show Prog _ Unit from do
  let i ← Scoreboard.get (.named "#index") points
  let answer ← (show Prog _ Int32 from do
    let needle ← Nbt.snapshot needles (Nbt.Access.root.at i)
    (find i needle).getD (-7)).getD (-9)
  (Nbt.set result .root (.i32 answer)).ignore

@[mcfunction] private def present := show Prog _ Unit from do
  let i ← Scoreboard.get (.named "#index") points
  let found ← (Nbt.snapshot needles (Nbt.Access.root.at i)).isSuccess
  if found then (Nbt.set result .root (.i32 1)).ignore
  else (Nbt.set result .root (.i32 0)).ignore

@[mcfunction] private def retained := show Prog _ Unit from do
  let needle ← Nbt.snapshot needles (Nbt.Access.root.at 0)
  Task.yield
  (Nbt.set needles (Nbt.Access.root.at 0) (.literal ⟨"edited"⟩)).ignore
  let answer ← find 0 needle
  (Nbt.set result .root (.i32 answer)).ignore

private def documents : Builder Unit := do
  global needles
  global rows
  global result

private def shortLived (settings : Settings) : Spec := build settings do
  documents
  entry "match" matchIndex.ref
  entry "present" present.ref

@[datapack]
public def registers : Spec := shortLived {ns := "snapshot_registers"}

@[datapack]
public def allStack : Spec := shortLived {ns := "snapshot_stack", registerBudget := 6}

@[datapack]
public def yielding : Spec := build {ns := "snapshot_yield", sliceBudget := 1000} do
  documents
  task "retain" retained.ref

open Lean Elab Command in
run_cmd do
  for artifact in [registers.artifact, allStack.artifact] do
    let lines := artifact.files.toList.flatMap fun file => file.contents.splitOn "\n"
    unless lines.any (fun line => line.contains "\"macro\"" && line.contains "set from" &&
        line.contains "\"draft\".\"value\"") do
      throwError "native query did not take its filter from the snapshot draft"
    if lines.any (fun line => line.contains "#heap_count" || line.contains "\"arena\" append from") then
      throwError "short-lived snapshots acquired invocation arena storage"
  let lines := yielding.artifact.files.toList.flatMap fun file => file.contents.splitOn "\n"
  unless lines.any (fun line => line.contains "\"arena\" append from" && line.contains "\"draft\"") do
    throwError "the snapshot live across suspension lost its arena allocation"

end Oria.Proofs.Fixtures.SnapshotOptimization
