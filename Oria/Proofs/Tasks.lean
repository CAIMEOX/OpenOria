module

import Oria
import Oria.Std.Command.Declarations
meta import Oria.Std.Command.Declarations
public import Oria.Datapack
meta import Oria
meta import Oria.Datapack

namespace Oria.Proofs.Tasks

open Oria Oria.Std Oria.Datapack

#guard Oria.Std.Command.Declarations.advancementGrant.cost == none
#guard Oria.Std.Command.Declarations.dataModify.cost == none
#guard Oria.Std.Command.Declarations.dataModifyStorage.cost == some 1

@[mcfunction]
private def storageWrite := show Prog _ Unit from do
  Task.checkpoint
  let v ← Nbt.literal (nbt% 41)
  (Data.write (.storage "task_receivers:data") (.key "n") v).discard

@[datapack]
private def storageReceiver : Spec := build {ns := "task_receivers"} do
  task "write" storageWrite.ref

@[mcfunction]
private def blockWrite := show Prog _ Unit from do
  Task.checkpoint
  let v ← Nbt.literal (nbt% 41)
  (Data.write (.block (.world (.absolute 0) (.absolute 64) (.absolute 0))) (.key "n") v).discard

/-- error: datapack `Oria.Proofs.Tasks.blockReceiver`: Unbounded task region: no native cost bound -/
#guard_msgs(error, substring := true) in
@[datapack]
private def blockReceiver : Spec := build {ns := "task_receivers"} do
  task "write" blockWrite.ref

@[mcfunction]
private def pause : Prog .suspension Unit := Task.yield

/--
error: datapack `Oria.Proofs.Tasks.synchronousEntry`: Invalid task:
-/
#guard_msgs(error, substring := true) in
@[datapack]
public def synchronousEntry : Spec := build {ns := "task_bad"} do
  entry "work" pause.ref

/--
error: datapack `Oria.Proofs.Tasks.smallBudget`: Task slice budget 1 is too small; minimum 75.
  Resume: 41 — task_small:zz_oria/task/resume
  Largest work region: 23 — Oria.Proofs.Tasks.pause (task_small:zz_oria/task/body/0/0/1)
  Largest park routine: 11 — Oria.Proofs.Tasks.pause (task_small:zz_oria/task/park/0/0/0)
-/
#guard_msgs(error, substring := true) in
@[datapack]
public def smallBudget : Spec := build {ns := "task_small", sliceBudget := 1} do
  task "work" pause.ref

private def unknownCost : Oria.Command.Ref ⟨[], Req.none, Eff.world⟩ :=
  { key := `tasks.external, template := .positional ["list"], cost := none }

@[mcfunction]
private def broadcast := show Prog _ Unit from do
  Task.checkpoint
  (Oria.Command.emit (unknownCost.call .nil)).ignore

@[mcfunction]
private def sendNotice := broadcast.call

@[mcfunction]
private def noticeTask := sendNotice.call

/--
error: datapack `Oria.Proofs.Tasks.unknownNative`: Unbounded task region: no native cost bound for command tasks.external
  Call path: task_unknown:work
  → Oria.Proofs.Tasks.noticeTask
  → Oria.Proofs.Tasks.sendNotice
  → Oria.Proofs.Tasks.broadcast (task_unknown:zz_oria/task/body/2/0/1)
-/
#guard_msgs(error, substring := true) in
@[datapack]
public def unknownNative : Spec := build {ns := "task_unknown", commands := some [unknownCost.declaration]} do
  task "work" noticeTask.ref

@[mcfunction]
private def loop : Val Int32 → Prog .pure Int32 :=
  Prog.fix fun again n => do
    if n <= 0 then return 0
    else again (n - 1)

@[mcfunction]
private def uncheckedLoop := show Prog _ Unit from do
  Task.checkpoint
  let n ← loop.call 10
  let _ ← Scoreboard.set (.named "#answer") "task.points" n
  return Val.unit

/--
error: datapack `Oria.Proofs.Tasks.unboundedLoop`: Unbounded task region: cycle without a checkpoint
  Call path: task_loop:work
  → Oria.Proofs.Tasks.uncheckedLoop (task_loop:zz_oria/task/body/0/0/1)
  → Oria.Proofs.Tasks.loop (task_loop:zz_oria/task/m1/b0)
  → Oria.Proofs.Tasks.loop.0 (task_loop:zz_oria/task/m2/b0)
  → Oria.Proofs.Tasks.loop.0 (task_loop:zz_oria/task/m2/b0)
-/
#guard_msgs(error, substring := true) in
@[datapack]
public def unboundedLoop : Spec := build {ns := "task_loop"} do
  task "work" uncheckedLoop.ref

end Oria.Proofs.Tasks
