module

public import Oria
public import Oria.Datapack
meta import Oria
meta import Oria.Datapack

namespace Oria.Proofs.Fixtures.Tasks

open Oria Oria.Std Oria.Datapack Oria.Persistent

private def points : Command.Objective := "task.points"
private def grade : Grade :=
  ⟨Req.none, Eff.world ||| Eff.random ||| Eff.scoreboardRead ||| Eff.scoreboardWrite ||| Eff.suspend ||| Eff.failure⟩

public structure Box where
  value : Int32
  deriving Oria.Object

@[value_type]
public structure Pair where
  left : Int32
  right : Int32
  deriving Oria.Object

@[mcfunction]
private def pair (seed : Val Int32) : Prog (Grade.suspension.seq .failure) Pair := do
  if seed < 0 then Prog.fail
  else
    Task.yield
    return {left := seed, right := seed + 1}

@[mcfunction]
private def sum : Val Int32 → Val Int32 → Prog .suspension Int32 :=
  Prog.fix fun again n acc => do
    if n <= 0 then return acc
    else
      Task.checkpoint
      again (n - 1) (acc + n)

@[mcfunction]
private def unbox (b : Val Box) : Prog .pure Int32 := return b.value

-- Retain a boxed argument across the call boundary so the pool exercises
-- per-slot allocation and cursor restoration even after leaf inlining.
@[mcfunction]
private def peek (b : Val Box) : Prog .pure Int32 := unbox.call b

@[root]
private def result : Root Int32 := Root.init (persist 0)

@[mcfunction]
private def setup := (Scoreboard.Objectives.add points .dummy).ignore

@[mcfunction]
private def accumulate : Val Int32 → Val Int32 → Prog grade Int32 :=
  Prog.fix fun again n acc => do
    if n <= 0 then return acc
    else
      Task.checkpoint
      Scoreboard.add (.one (.named "#effects")) points 1
      let y ← again (n - 1) (acc + 1)
      return y + n

@[mcfunction]
private def middle (n seed : Val Int32) : Prog grade Int32 := do
  let x ← accumulate.call n seed
  return x + seed

@[mcfunction]
private def work := show Prog _ Unit from do
  let seed ← Scoreboard.get (.named "#input") points
  let box ← Box.mk seed
  Task.yield
  let x ← middle.call 40 seed
  let p ← pair.call 10
  Scoreboard.set (.named "#pair") points (p.left + p.right)
  let total ← sum.call 20 0
  Scoreboard.set (.named "#tail") points total
  let other ← Box.mk (seed + 1)
  let old ← peek.call box
  let next ← peek.call other
  Scoreboard.set (.named "#answer") points (x + old + next)
  let saved ← persist (x + old + next)
  result := saved

@[mcfunction]
private def failing : Val Int32 → Prog grade Int32 :=
  Prog.fix fun again n => do
    if n <= 0 then Prog.fail
    else
      Task.checkpoint
      let x ← again (n - 1)
      return x + n

@[mcfunction]
private def recovery := show Prog _ Unit from do
  let x ← (failing.call 15).getD (-7)
  Scoreboard.set (.named "#caught") points x

@[mcfunction]
private def failTask : Prog (Grade.suspension.seq .failure) Unit := do
  Task.yield
  Prog.fail

@[mcfunction]
private def plain := show Prog _ Unit from do
  (Tellraw.text .all "Task started").ignore
  let bars ← Bossbar.list
  let roll ← Random.value (.between (.static 1) (.static 6))
  Scoreboard.set (.named "#bars") points bars
  Scoreboard.set (.named "#roll") points roll
  (Scoreboard.set (.named "#plain") points 1).discard

@[mcfunction]
private def signal := show Prog _ Unit from do
  Task.yield
  let n ← Scoreboard.get (.named "#input") points
  if n < 0 then Prog.fail
  (Scoreboard.add (.one (.named "#signals")) points 1).discard

private def alternating : Prog .suspension Int32 := do
  let rec even (n : Val Int32) : Prog .suspension Int32 := do
    if n <= 0 then return 0
    Task.yield
    odd (n - 1),
    odd (n : Val Int32) : Prog .suspension Int32 := do
      if n <= 0 then return 17
      even (n - 1)
  even 5

@[mcfunction]
private def twice := show Prog _ Unit from do
  signal.call
  Scoreboard.add (.one (.named "#signals")) points 10
  (signal.call).discard
  let paired ← alternating
  (Scoreboard.set (.named "#paired") points paired).discard

@[mcfunction]
private def pause : Prog .suspension Unit := Task.yield

@[mcfunction]
private def callPause : Prog .suspension Unit := do
  pause.call
  Task.yield

@[datapack]
public def singleCaller : Spec := build {ns := "single_caller"} do
  task "work" callPause.ref

@[mcfunction]
private def dormant : Prog .suspension Unit := do
  if (0 : Val Int32) == 1 then pause.call
  else return Val.unit

@[mcfunction]
private def clobber := show Prog _ Unit from do
  let x ← Scoreboard.get (.named "#noise") points
  let b ← Box.mk (x + 1000)
  let n ← peek.call b
  Scoreboard.set (.named "#noise") points n

@[mcfunction]
private def snapshot := show Prog _ Unit from do
  let n ← result
  Scoreboard.set (.named "#root") points n

private def entries (id : ResourceId) : Builder Unit := do
  onLoad setup.ref
  root id result
  collector "gc"
  task "start" work.ref
  task "alias" work.ref
  task "recovery" recovery.ref
  task "fail" failTask.ref
  task "plain" plain.ref
  task "signal" signal.ref
  task "twice" twice.ref
  entry "clobber" clobber.ref
  entry "snapshot" snapshot.ref

@[datapack]
public def specimen : Spec := build {ns := "task_test", sliceBudget := 200} (entries "task_test:result")

@[datapack]
public def spilled : Spec := build {ns := "task_stack", registerBudget := 6, sliceBudget := 512} (entries "task_stack:result")

@[datapack]
public def synchronous : Spec := build {ns := "task_sync"} do
  onLoad setup.ref
  entry "plain" plain.ref
  entry "dormant" dormant.ref

private def pulseGrade : Grade :=
  ⟨Req.dimension, grade.eff⟩

private def pulse (first : Bool) :
    Prog ⟨Req.dimension, Eff.world ||| Eff.scoreboardRead ||| Eff.scoreboardWrite ||| Eff.random ||| Eff.failure⟩ Unit := do
  let tick ← Time.gameTime
  Scoreboard.set (.named (if first then "#tick.a" else "#tick.b")) points tick
  (Scoreboard.add (.one (.named (if first then "#steps.a" else "#steps.b"))) points 1).discard

@[mcfunction]
private def pulses : Val Int32 → Prog pulseGrade Unit :=
  Prog.fix fun again n => do
    if n <= 0 then return Val.unit
    else
      pulse true
      Task.yield
      again (n - 1)

@[mcfunction]
private def arenaA := show Prog _ Unit from do
  let seed ← Scoreboard.get (.named "#input.a") points
  let first ← Box.mk seed
  pulses.call 8
  let later ← Box.mk (seed + 1)
  let a ← peek.call first
  let b ← peek.call later
  Scoreboard.set (.named "#first.a") points a
  (Scoreboard.set (.named "#later.a") points b).discard

@[mcfunction]
private def arenaB := show Prog _ Unit from do
  let seed ← Scoreboard.get (.named "#input.b") points
  let first ← Box.mk seed
  pulse false
  Task.yield
  pulse false
  let later ← Box.mk (seed + 1)
  let a ← peek.call first
  let b ← peek.call later
  Scoreboard.set (.named "#first.b") points a
  (Scoreboard.set (.named "#later.b") points b).discard

@[root]
private def shared : Root (Ref Int32) := Root.init do
  Ref.new (← persist (0 : Val Int32))

private def split := show Prog _ Unit from do
  let cell ← shared
  let old ← Ref.get cell
  Task.yield
  Ref.set cell (← persist (old + 1))

@[mcfunction]
private def splitA := split

@[mcfunction]
private def splitB := split

@[mcfunction]
private def increment := show Prog _ Unit from do
  let cell ← shared
  let old ← Ref.get cell
  Ref.set cell (← persist (old + 1))

private def commit := show Prog _ Unit from do
  Task.yield
  increment.call

@[mcfunction]
private def commitA := commit

@[mcfunction]
private def commitB := commit

@[mcfunction]
private def resetShared := show Prog _ Unit from do
  let cell ← shared
  Ref.set cell (← persist (0 : Val Int32))

@[mcfunction]
private def observeShared := show Prog _ Unit from do
  let cell ← shared
  let value ← Ref.get cell
  (Scoreboard.set (.named "#shared") points value).discard

@[mcfunction]
private def remember := show Prog _ Unit from do
  let cell ← shared
  Task.yield
  Task.yield
  let value ← Ref.get cell
  (Scoreboard.set (.named "#oldRef") points value).discard

@[mcfunction]
private def replaceShared := show Prog _ Unit from do
  let cell ← Ref.new (← persist (91 : Val Int32))
  shared := cell

private def hold := show Prog _ Unit from do
  let seed ← Scoreboard.get (.named "#input.a") points
  let box ← Box.mk seed
  let rec loop (n : Val Int32) : Prog grade.handled Unit := do
    if n > 0 then
      (Scoreboard.add (.one (.named "#holding")) points 1).ignore
      Task.yield
      loop (← peek.call box)
    else return Val.unit
  loop seed

@[mcfunction]
private def holdA := hold

@[mcfunction]
private def holdB := hold

private def overlapping (resultId sharedId : ResourceId) : Builder Unit := do
  entries resultId
  root sharedId shared
  task "a" arenaA.ref
  task "a-alias" arenaA.ref
  task "b" arenaB.ref
  task "split-a" splitA.ref
  task "split-b" splitB.ref
  task "commit-a" commitA.ref
  task "commit-b" commitB.ref
  task "remember" remember.ref
  task "replace" replaceShared.ref
  task "hold-a" holdA.ref
  task "hold-b" holdB.ref
  entry "reset-shared" resetShared.ref
  entry "observe-shared" observeShared.ref

@[datapack]
public def pooled : Spec := build {ns := "task_pool", taskSlots := 2, sliceBudget := 8000} do
  overlapping "task_pool:result" "task_pool:shared"

@[datapack]
public def pooledSpilled : Spec :=
  build {ns := "pool_stack", taskSlots := 2, registerBudget := 6, sliceBudget := 8000} do
    overlapping "pool_stack:result" "pool_stack:shared"

private def retainTask (spec : Spec) (keep : Option PublicFunctionPath) : Spec :=
  { spec with registrations := spec.registrations.filter fun
      | .task path .. => some path == keep
      | _ => true }

@[datapack]
public def oneAfterPool : Spec := retainTask pooled (some "hold-a")

@[datapack]
public def noneAfterPool : Spec := retainTask pooledSpilled none

@[datapack]
public def noneAfterDirect : Spec := retainTask pooled none

@[datapack]
public def slotNeighbor : Spec := build {ns := "task_pool.task.s0", objective := some "neighbor.oria"} do
  root "task_pool.task.s0:shared" shared
  entry "replace" replaceShared.ref
  entry "observe" observeShared.ref

-- A neighboring namespace can own a synchronous arena and schedule its own task.
-- Both public paths also exercise the choice of a later private directory.
@[datapack]
public def taskNeighbor : Spec := build {ns := "task_pool.task"} do
  entry "zz_oria/load" clobber.ref
  task "zzzz/work" callPause.ref

end Oria.Proofs.Fixtures.Tasks
