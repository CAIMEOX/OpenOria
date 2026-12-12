module

public import Oria.Compiler.Lower.DP121.Task
import Oria.Compiler.Lower.DP121.Command
import Oria.Compiler.Lower.DP121.Cost
import Oria.Compiler.Lower.DP121.Phase
import Oria.Runtime.Tasks

namespace Oria.Lower.DP121.Scheduler

open Oria.Target.DP121 Oria.Runtime.Tasks

/-- A task definition before target sharing, with its final Machine call closure. -/
public structure Owner where
  member : Nat
  source : Lean.Name
  reachable : Std.HashSet Nat

private structure Diagnostics where
  status : Score
  slices : Score
  parks : Score

private structure OwnerLayout where
  owner : Owner
  code : Nat
  minimum : Score
  reserve : Score

private structure Slot where
  index : Nat
  owner : Score
  stamp : Score
  path : StoragePath
  starts : Std.HashMap Nat (FunctionRef .plain)
  slice : FunctionRef .plain
  dispatch : FunctionRef .plain

private structure Driver where
  config : Config
  wake : FunctionRef .plain
  round : FunctionRef .plain
  error : FunctionRef .plain
  readTick : FunctionRef .plain
  init : FunctionRef .plain

public structure Generated where
  functions : List PackedFunction
  entries : Std.HashMap Nat Task.Entry
  load : List (Command .plain)
  regions : Array TaskBoundary
  private driver : Driver
  private slots : Array Slot
  private owners : Array OwnerLayout

private def score (config : Config) (token : Oria.Command.SyntaxToken) (h : OrdinaryName token := by decide) : Score :=
  ⟨.ofToken token h, config.objective⟩

public def live (config : Config) : Score := score config "#task.live"

private def numbered (config : Config) (stem : String) (i : Nat) : Except Diagnostic Score := do
  let token ← Oria.Command.SyntaxToken.parse s!"#task.{stem}.{i}"
  return ⟨← ScoreHolder.checked token, config.objective⟩

/-- Each slot retains its entire arena in place at a fixed NBT address. -/
public def workspace (base : Workspace) (i : Nat) : Workspace :=
  Oria.Runtime.Placement.workspace (.slot i) base.storage

private def definition (ref : FunctionRef .plain) (commands : List (Command .plain)) : PackedFunction :=
  ⟨.plain, ⟨ref, .plain commands.toArray⟩⟩

private def set (target : Score) (value : Int32) : Command .plain :=
  .scoreboard (.set target value)

/-- Discard a previous pool at load. A fresh synchronous pack leaves the live score absent. -/
public def resetPool (config : Config) (base : Workspace) (install : Bool) : List (Command .plain) :=
  let active := live config
  let zero := set active 0
  [.data (.remove (base.field "slots")),
    if install then zero else .when .positive (.matches active (.atLeast 1)) zero]

private def assign (target source : Score) : Command .plain :=
  .scoreboard (.operation target .assign source)

private def select (source : Score) (value : Int32) (target : FunctionRef .plain) : Command .plain :=
  .when .positive (.matches source (.exact value)) (.returnRun (.function target))

private def changeCount (target : Score) : OccupancyChange → List (Command .plain)
  | .allocate => [.scoreboard (.add target 1 (by decide))]
  | .retain => []
  | .release => [.scoreboard (.remove target 1 (by decide))]

private def free (config : Config) (slot : Slot) : List (Command .plain) :=
  [.data (.remove slot.path), set slot.owner 0] ++ changeCount (live config) .release

private def due (tick : Score) (slot : Slot) (command : Command .plain) : Command .plain :=
  .when .positive (.matches slot.owner (.atLeast 1)) (.when .negative (.compare slot.stamp .equal tick) command)

private def wake (driver : Driver) (budget : Int32) : PackedFunction :=
  let config := driver.config
  let quota := score config "#task.share"
  let cap := score config "#task.cap"
  definition driver.wake [
    Phase.guard config.objective, .when .negative (.matches (live config) (.atLeast 1)) (.returnValue 0),
    .store .result (.score cap) .commandLimit,
    set quota budget, .scoreboard (.operation quota .minimum cap),
    Phase.set config.objective .task, .function driver.readTick,
    .when .positive (.compare quota .less (score config "#task.driver")) (.returnRun (.function driver.error)),
    .returnRun (.function driver.round)]

/-- Assemble the slot driver and public wrappers. Numeric quotas are installed after layout. -/
public def generate {capacity k : Nat} (config : Config) (bank : Layout k) (base : Workspace)
    (owners : List Owner) (bodies : Vector Task.Generated capacity) : Except Diagnostic Generated := do
  let ref := config.function
  let wake ← ref "resume"
  let round ← ref "round"
  let error ← ref "budget-error"
  let readTick ← ref "tick"
  let init ← ref "quota"
  let finish ← ref "after-round"
  let lookup ← ref "owner-quota"
  let publish ← ref "owner-status"
  let objective := config.objective
  let tick := score config "#task.tick"
  let owner := score config "#task.owner"
  let status := score config "#task.status"
  let minimum := score config "#task.minimum"
  let reserve := score config "#task.reserve"
  let fuel := score config "#task.fuel"
  let quota := score config "#task.share"
  let count := score config "#task.due"
  let active := live config
  let clock : List Oria.Command.SyntaxToken :=
    ["execute", "in", "minecraft:overworld", "run", "time", "query", "gametime"]
  let query ← Command.fragment config bank "tick-query" (some 2)
    (.spaced (clock.map Oria.Command.Fragment.token)) { result := some tick } (temporaries := .preserves)
  let mut functions := definition readTick (query.commands ++ [.returnValue 0]) :: query.helpers
  functions := definition finish [
    .when .positive (.matches active (.atLeast 1)) (.schedule wake),
    Phase.leave objective, .returnValue 0] :: functions
  let mut normal := []
  let mut errors := []
  let mut layouts := #[]
  let mut slots := #[]
  let mut load := resetPool config base true ++ [.function init]
  for i in List.finRange capacity do
    let body := bodies[i]
    let group := s!"driver/{i.val}"
    let slice ← ref (group ++ "/slice")
    let run ← ref (group ++ "/run")
    let expire ← ref (group ++ "/budget-error")
    let path : StoragePath := ⟨base.storage, Oria.Runtime.slotPath i.val⟩
    let slot : Slot := ⟨i.val, ← numbered config "owner" i.val, ← numbered config "stamp" i.val,
      path, body.starts, slice, body.dispatch⟩
    let space := workspace base i.val
    slots := slots.push slot
    load := load ++ [set slot.owner 0, set slot.stamp 0]
    normal := normal ++ [due tick slot (.function run)]
    errors := errors ++ [due tick slot (.function expire)]
    functions := functions ++ [
      definition slice [
        assign fuel quota, .scoreboard (.operation fuel .subtract reserve),
        set status Status.failed.code,
        Stack.move ⟨.score (score config "#task.pc"), .loc (.storage (space.field "pc"))⟩,
        Stack.move ⟨.score (score config "#heap_count"), .loc (.storage (space.field "cursor"))⟩,
        .returnRun (.function slot.dispatch)],
      definition run ([
        assign owner slot.owner, .function lookup,
        .when .positive (.compare quota .less minimum) (.returnRun (.function expire)),
        assign slot.stamp tick, .function slice, .function publish,
        .when .positive (.matches status (.exact Status.active.code)) (.returnValue 0)] ++
        free config slot ++ [.returnValue 0]),
      definition expire ([assign owner slot.owner, set status Status.budgetError.code, .function publish] ++
        free config slot ++ [.returnValue 0])]
  let countDue := slots.toList.map (fun slot => due tick slot (.scoreboard (.add count 1 (by decide))))
  functions := functions ++ [
    definition round ([set count 0] ++ countDue ++ [
      .when .negative (.matches count (.atLeast 1)) (.returnRun (.function finish)),
      .scoreboard (.operation quota .subtract (score config "#task.driver")),
      .scoreboard (.operation quota .divide count)] ++ normal ++ [.returnRun (.function finish)]),
    definition error (errors ++ [.returnRun (.function finish)])]
  let mut quotas := []
  let mut reports := []
  let mut entries := {}
  for (spec, i) in owners.zipIdx do
    let code := i + 1
    let tag := Int32.ofNat code
    let diag : Diagnostics := ⟨← numbered config "status" code, ← numbered config "slices" code,
      ← numbered config "parks" code⟩
    let layout : OwnerLayout := ⟨spec, code, ← numbered config "minimum" code, ← numbered config "reserve" code⟩
    layouts := layouts.push layout
    load := load ++ [set diag.status Status.idle.code, set diag.slices 0, set diag.parks 0]
    let stem := s!"owner/{code}"
    let limit ← ref (stem ++ "/quota")
    let record ← ref (stem ++ "/status")
    let start ← ref (stem ++ "/start")
    let cancel ← ref (stem ++ "/cancel")
    quotas := quotas ++ [select owner tag limit]
    reports := reports ++ [select owner tag record]
    functions := functions ++ [
      definition limit [assign minimum layout.minimum, assign reserve layout.reserve, .returnValue 0],
      definition record [assign diag.status status,
        .when .positive (.matches status (.atMost Status.failed.code)) (.scoreboard (.add diag.slices 1 (by decide))),
        .when .positive (.matches status (.exact Status.active.code)) (.scoreboard (.add diag.parks 1 (by decide))),
        .returnValue 0]]
    let mut allocate := []
    let mut cancelCases := []
    for slot in slots do
      let some launch := slot.starts[spec.member]? | throw (.invalidTask "missing slot initializer")
      let takeSlot ← ref (stem ++ s!"/start/{slot.index}")
      let cancelSlot ← ref (stem ++ s!"/cancel/{slot.index}")
      allocate := allocate ++ [select slot.owner 0 takeSlot]
      cancelCases := cancelCases ++ [select slot.owner tag cancelSlot]
      functions := functions ++ [
        definition takeSlot ([Phase.set objective .entry, .function readTick, .function launch,
          assign slot.stamp tick, set slot.owner tag, set diag.status Status.active.code,
          set diag.slices 0, set diag.parks 0] ++ changeCount active .allocate ++ [
          .when .positive (.matches active (.exact 1)) (.schedule wake),
          Phase.leave objective, .returnValue 0]),
        definition cancelSlot ([Phase.set objective .entry, set diag.status Status.cancelled.code] ++
          free config slot ++ [Phase.leave objective, .returnValue 0])]
    let rejectDuplicate := slots.toList.map (fun slot => Command.when .positive (.matches slot.owner (.exact tag)) .returnFail)
    functions := functions ++ [
      definition start ([Phase.guard objective] ++ rejectDuplicate ++ allocate ++ [.returnFail]),
      definition cancel ([Phase.guard objective] ++ cancelCases ++ [.returnFail])]
    entries := entries.insert spec.member ⟨start, cancel⟩
  functions := functions ++ [
    definition lookup (quotas ++ [.returnValue 0]), definition publish (reports ++ [.returnValue 0])]
  let regions := bodies.toArray.flatMap (·.regions)
  return ⟨functions, entries, load, regions, ⟨config, wake, round, error, readTick, init⟩, slots, layouts⟩

/-- Quota targets survive sharing and tail layout under their structured names. -/
public def fixed (p : Generated) : Std.HashSet String :=
  p.slots.foldl (fun acc s => (acc.insert s.slice.id.render).insert s.dispatch.id.render)
    (((Metering.cuts p.regions).insert p.driver.round.id.render).insert p.driver.error.id.render)

/-- Price the optimized physical regions and the whole callback, then install the
quota constants and entry guards. The callback's bounded scan is shared by all jobs. -/
public def finish (p : Generated) (defs : Array PackedFunction) (owners : Std.HashMap String Lean.Name) :
    Except Diagnostic (Array PackedFunction × Datapack.Report.Task) := do
  let config := p.driver.config
  let budget ← Metering.amount config.sliceBudget
  let wakeFn := wake p.driver budget.val
  let graph := defs.push wakeFn
  let cuts := Metering.cuts p.regions
  let slices := p.slots.map (·.slice)
  let driverCuts := slices.foldl (fun acc f => acc.insert f.id.render) cuts
  let (measured, credits) ← Cost.analyze graph cuts (slices ++ Metering.roots p.regions) owners
  let controls ← Cost.bounds graph driverCuts #[p.driver.wake] owners
  let errors ← Cost.bounds graph (driverCuts.insert p.driver.round.id.render) #[p.driver.wake] owners
  let driverCost := (← Metering.cost controls p.driver.wake) + 1
  let errorCost := (← Metering.cost errors p.driver.wake) + 1
  let regions ← Metering.priceRegions p.regions owners measured
  let mut resume := Metering.charge owners p.driver.wake 0
  for slice in slices do
    let n ← Metering.cost measured slice
    if n > resume.cost then resume := Metering.charge owners slice n
  let mut limiting : Option TaskBudget := none
  let mut reports : Array Datapack.Report.TaskOwner := #[]
  let mut constants := [set (score config "#task.driver") (← Metering.amount driverCost).val]
  for spec in p.owners do
    let reached := regions.filter fun r => spec.owner.reachable.contains r.boundary.member
    let fallback := Metering.charge owners p.driver.wake 0
    let work := Metering.largest reached (·.work) fallback
    let park := Metering.largest reached (·.park) fallback
    let bound : TaskBudget := {
      configured := config.sliceBudget, capacity := p.slots.size, driver := driverCost, resume, work, park }
    if limiting.all (fun earlier => earlier.sliceMinimum < bound.sliceMinimum) then
      limiting := some bound
    let target := match work.frame with | .physical name _ => name | .source name => name.toString
    reports := reports.push ⟨spec.code, spec.owner.source, bound.sliceMinimum, target⟩
    constants := constants ++ [set spec.minimum (← Metering.amount bound.sliceMinimum).val,
      set spec.reserve (← Metering.amount (resume.cost + park.cost)).val]
  let some bound := limiting | throw (.invalidTask "empty scheduler")
  if config.sliceBudget < bound.minimum then throw (.taskBudgetTooSmall bound)
  let metered ← Metering.install config.objective defs regions (fixed p) credits config.directory
  let profile : Datapack.Report.Task := {
    configuredBudget := config.sliceBudget, minimumRequired := bound.minimum, resumeCost := resume.cost,
    maxWorkCost := (Metering.largest regions (·.work) bound.work).cost,
    maxParkCost := (Metering.largest regions (·.park) bound.park).cost,
    regions := Metering.reportRegions regions owners, capacity := bound.capacity,
    driverCost, errorCost, owners := reports }
  return ((metered.push wakeFn).push (definition p.driver.init constants), profile)

end Oria.Lower.DP121.Scheduler
