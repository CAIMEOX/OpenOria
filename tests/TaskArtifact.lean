module

import Oria.Datapack
import Oria.Proofs.Fixtures.Tasks
meta import Oria.Datapack
meta import Oria.Proofs.Fixtures.Tasks

open Oria Oria.Datapack in
run_cmd do
  let env ← Lean.getEnv
  for spec in [Oria.Proofs.Fixtures.Tasks.pooled, Oria.Proofs.Fixtures.Tasks.pooledSpilled] do
    let .ok (_, report) := compileWithReport env spec | throwError "cannot profile the task pool"
    let .ok (_, direct) := compileWithReport env { spec with settings.taskSlots := 1 }
      | throwError "cannot profile the single-slot variant"
    let some quota := report.task | throwError "missing task report"
    unless quota.capacity == 2 && quota.errorCost < quota.driverCost &&
        report.functionCount > direct.functionCount && report.bytes > direct.bytes do
      throwError "incorrect task pool profile for {spec.settings.ns.render}"
    let maximum := quota.owners.foldl (fun n owner => max n owner.minimum) 0
    unless quota.minimumRequired == quota.driverCost + quota.capacity * maximum do
      throwError "full-round minimum does not cover all due slots"
    let exact := { spec with settings.sliceBudget := quota.minimumRequired }
    let .ok _ := compileWithReport env exact | throwError "full-round minimum was rejected"
    let below := { spec with settings.sliceBudget := quota.minimumRequired - 1 }
    let .error (.taskBudgetTooSmall bound) := compileWithReport env below
      | throwError "expected full-round budget diagnostic"
    let .physical _ (some _) := bound.work.frame | throwError "missing source and physical region"
    unless bound.minimum == quota.minimumRequired && bound.capacity == 2 do
      throwError "budget diagnostic differs from the task report"

open Oria.Proofs.Fixtures.Tasks

private def checkPool (ns : String) (artifact : Oria.Datapack.Artifact) : IO Unit := do
  let scheduled := artifact.files.toList.flatMap fun file =>
    (file.contents.splitOn "\n").filter (·.contains "schedule function")
  if scheduled.isEmpty || !scheduled.all (·.contains (ns ++ ":zz_oria/task/resume 1t replace")) then
    throw (.userError "the pack must schedule a single driver function")
  for slot in [0, 1] do
    unless artifact.files.any (·.contents.contains s!"{ns}:runtime \"tasks\".\"slots\".\"s{slot}\".\"arena\"") do
      throw (.userError s!"missing arena for slot {slot}")
    unless artifact.files.any (·.path.toString.startsWith s!"data/{ns}/function/zz_oria/task/slot/{slot}/") do
      throw (.userError s!"missing private functions for slot {slot}")

private def checkPlacement (spec : Oria.Datapack.Spec) (artifact : Oria.Datapack.Artifact) : IO Unit := do
  let ns := spec.settings.ns.render
  let root := s!"data/{ns}/function/"
  for file in artifact.files do
    if file.path.extension == some "mcfunction" && !file.path.toString.startsWith root then
      throw (.userError s!"foreign function in {ns}: {file.path}")
    if file.contents.contains s!"storage {ns}.task:runtime" then
      throw (.userError s!"foreign task storage in {ns}: {file.path}")

public def main (args : List String) : IO Unit := do
  match args with
  | [output] => specimen.artifact.writeTo output
  | [output, "stack"] => spilled.artifact.writeTo output
  | [output, "pool"] => pooled.artifact.writeTo output
  | [output, "pool-stack"] => pooledSpilled.artifact.writeTo output
  | [output, "one-after-pool"] => oneAfterPool.artifact.writeTo output
  | [output, "none-after-pool"] => noneAfterPool.artifact.writeTo output
  | [output, "none-after-direct"] => noneAfterDirect.artifact.writeTo output
  | [output, "neighbor"] => slotNeighbor.artifact.writeTo output
  | [output, "task-neighbor"] => taskNeighbor.artifact.writeTo output
  | [] =>
      if singleCaller.artifact.files.any (·.contents.contains "\"return\"") then
        throw (.userError "a single return destination must not require a saved selector")
      for file in synchronous.artifact.files do
        let path := file.path.toString
        let migration := path == "data/task_sync/function/zz_oria/load.mcfunction" ||
          path == "data/task_sync/function/zz_oria/load/retire-direct.mcfunction"
        if (!migration && file.contents.contains "#task.") || file.contents.contains "schedule function" ||
            path.startsWith "data/task_sync/function/zz_oria/task/" then
          throw (.userError "synchronous program contains task runtime")
      for artifact in [specimen.artifact, spilled.artifact, pooled.artifact, pooledSpilled.artifact] do
        unless artifact.files.any (·.contents.contains "schedule function") do
          throw (.userError "task wakeup was not emitted")
        unless artifact.files.any (·.contents.contains "scoreboard players remove #task.fuel") do
          throw (.userError "task fuel was not charged")
        unless artifact.files.any (·.contents.contains "scoreboard players add #task.fuel") do
          throw (.userError "short task branches did not return unused fuel")
      checkPool "task_pool" pooled.artifact
      checkPool "pool_stack" pooledSpilled.artifact
      for (spec, artifact) in [(synchronous, synchronous.artifact), (specimen, specimen.artifact),
          (pooled, pooled.artifact), (taskNeighbor, taskNeighbor.artifact)] do
        checkPlacement spec artifact
      let root := "data/task_pool.task/function/"
      let paths := taskNeighbor.artifact.files.filterMap fun file =>
        if file.path.extension == some "mcfunction" then some file.path.toString else none
      let expected := #["zz_oria/load", "zzzz/work", "zzzz/work/cancel"]
      unless paths.take expected.size == expected.map (fun name => root ++ name ++ ".mcfunction") &&
          (paths.drop expected.size).all (·.startsWith (root ++ "zzzzz_oria/")) do
        throw (.userError "private functions must sort after every public entry and cancellation path")
      let neighbor := Std.HashSet.ofArray <| (slotNeighbor.artifact.files.filter
        (·.path.extension == some "mcfunction")).map (·.path)
      for file in pooled.artifact.files do
        if neighbor.contains file.path then throw (.userError s!"packs share function {file.path}")
  | _ => throw (.userError "usage: lake exe task-artifact-test [empty-directory [variant]]")
