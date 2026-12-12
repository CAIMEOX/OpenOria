module

public import Oria.Diagnostic
public import Lean.Data.Json.FromToJson.Basic
public import Lean.Elab.Deriving.FromToJson
import Lean.PrivateName

set_option doc.verso true
set_option linter.missingDocs true

namespace Oria.Datapack

namespace Report

/-- Final physical files and certified allocation statistics for one source definition. -/
public structure Source where
  /-- Kernel identity, including the module of a private definition. -/
  source : Lean.Name
  /-- Files owned after helper sharing and tail layout. -/
  files : Nat := 0
  /-- Physical command lines in those files. -/
  commands : Nat := 0
  /-- Reusable local spill slots in the function frame. -/
  slots : Nat
  /-- Static call sites that save at least one ordinary register. -/
  saveSites : Nat
  /-- Sum of saved register words at the allocation plan's call sites. -/
  savedWords : Nat
  /-- Maximum saved words at one call site. -/
  peakSaved : Nat
  /-- Number of ordinary registers in the transitive clobber set. -/
  clobbers : Nat
  deriving Lean.ToJson

/-- Worst-case work and parking costs of one optimized yield-free region. -/
public structure Region where
  /-- Work function's exact Minecraft resource location. -/
  work : String
  /-- Parking function's exact Minecraft resource location. -/
  park : String
  /-- Source owner recorded at emission. -/
  source : Option Lean.Name
  /-- Admission charge of the work path. -/
  workCost : Nat
  /-- Reserve required by the parking path. -/
  parkCost : Nat
  deriving Lean.ToJson

/-- Quota and diagnostic identity of one registered task definition in a slot pool. -/
public structure TaskOwner where
  /-- The suffix of the owner's status, slice and park scores. -/
  id : Nat
  /-- Kernel identity of the task definition shared by its aliases. -/
  source : Lean.Name
  /-- Smallest share that can restore this task, run a region, and handle its exit. -/
  minimum : Nat
  /-- Physical identity of the largest reachable work region. -/
  limitingRegion : String
  deriving Lean.ToJson

/-- Admission parameters shared with the metered runtime. -/
public structure Task where
  /-- Pack's configured callback cap. -/
  configuredBudget : Nat
  /-- Smallest valid callback cap for all slots to progress. -/
  minimumRequired : Nat
  /-- Bootstrap charge before a region begins. -/
  resumeCost : Nat
  /-- Largest work-path charge. -/
  maxWorkCost : Nat
  /-- Largest parking reserve. -/
  maxParkCost : Nat
  /-- Regions ordered by descending work cost, then by physical identity. -/
  regions : Array Region
  /-- Maximum number of live task definitions. -/
  capacity : Nat := 1
  /-- Scheduler reserve before dividing the remaining quota among due slots. -/
  driverCost : Nat := 0
  /-- Command quota sufficient for the scheduler's error-only callback. -/
  errorCost : Nat := 0
  /-- Per-owner admission bounds and diagnostic identifiers. -/
  owners : Array TaskOwner := #[]
  deriving Lean.ToJson

end Report

/-- Compile-time profile of one complete, installable artifact. Counts are static;
task quotas are upper bounds for execution between yield points. -/
public structure Report where
  /-- Data-pack namespace. -/
  packNamespace : String
  /-- Configured score register budget, including the six reserved scores. -/
  registerBudget : Nat
  /-- Configured task slice budget. -/
  sliceBudget : Nat
  /-- All surviving function files in the checked target. -/
  functionCount : Nat := 0
  /-- Published function files, including task launch and cancellation. -/
  publicFunctions : Nat := 0
  /-- Internal plain function files. -/
  internalPlain : Nat := 0
  /-- Internal macro function files. -/
  internalMacro : Nat := 0
  /-- Command lines across the final function bodies. -/
  commands : Nat := 0
  /-- Emitted JSON files, including generated Minecraft function tags. -/
  jsonFiles : Nat := 0
  /-- JSON resources registered in the specification. -/
  declaredResources : Nat := 0
  /-- Sum of UTF-8 file content sizes, before compression. -/
  bytes : Nat := 0
  /-- Shared runtime files outside the source function inventory. -/
  runtimeFiles : Nat := 0
  /-- Physical command lines in shared runtime files. -/
  runtimeCommands : Nat := 0
  /-- Source rows ordered by command count, spill slots and identity. -/
  sources : Array Report.Source := #[]
  /-- Admission bounds when the pack registers cooperative tasks. -/
  task : Option Report.Task := none
  deriving Lean.ToJson

-- Report rows have a typed numeric prefix and a breakable source/path column.
-- Lean's termination-diagnostic table returns a fixed string; keeping the trailing
-- column as a document lets the caller select the final rendering width.
private def table {n : Nat} (headers : Vector String n) (last : Std.Format)
    (rows : Array (Vector Nat n × Std.Format)) : Std.Format :=
  let cells := rows.map fun (ns, name) => (ns.map toString, name)
  let widths := Vector.ofFn fun i : Fin n => cells.foldl (fun w (ns,_) => max w (ns.get i).length) (headers.get i).length
  let row (ns : Vector String n) (name : Std.Format) :=
    let cols := (List.finRange n).map fun i =>
      let word := ns.get i
      Std.Format.text (String.ofList (List.replicate (widths.get i - word.length) ' ')) ++ Std.Format.text word
    Std.Format.group (Std.Format.joinSep cols "  " ++ Std.Format.nest 2 (Std.Format.line ++ name))
  Std.Format.joinSep (row headers last :: cells.toList.map fun (ns, name) => row ns name) Std.Format.line

/-- Human-readable counterpart of the machine-readable JSON profile. -/
public def Report.format (r : Report) : Std.Format := private_decl% (Id.run do
  let num := Std.format (α := Nat)
  let nl := Std.Format.line
  let mut rows : Array Std.Format := #[
    "Datapack " ++ r.packNamespace ++ "  registers=" ++ num r.registerBudget ++ "  slice=" ++ num r.sliceBudget,
    "Functions=" ++ num r.functionCount ++ "  public=" ++ num r.publicFunctions ++ "  internal=" ++ num r.internalPlain ++
      "  macro=" ++ num r.internalMacro ++ "  commands=" ++ num r.commands,
    "JSON=" ++ num r.jsonFiles ++ "  declared=" ++ num r.declaredResources ++ "  bytes=" ++ num r.bytes,
    "Source functions",
    table #v["commands", "files", "slots", "save-sites", "saved-words", "peak", "clobbers"] "source" (r.sources.map fun s =>
      (#v[s.commands, s.files, s.slots, s.saveSites, s.savedWords, s.peakSaved, s.clobbers], (Lean.privateToUserName s.source).toString)),
    "Shared runtime: " ++ num r.runtimeFiles ++ " files, " ++ num r.runtimeCommands ++ " commands"]
  if let some t := r.task then
    rows := rows.push ("Task minimum=" ++ num t.minimumRequired ++ "  resume=" ++ num t.resumeCost ++
      "  work=" ++ num t.maxWorkCost ++ "  park=" ++ num t.maxParkCost)
    if t.capacity > 1 then
      rows := rows.push ("Slots=" ++ num t.capacity ++ "  scheduler=" ++ num t.driverCost ++
        "  budget-error=" ++ num t.errorCost)
      rows := rows.push (table #v["owner", "minimum"] "source / limiting region" (t.owners.map fun o =>
        (#v[o.id, o.minimum], Std.Format.group (Std.Format.text
          (Lean.privateToUserName o.source).toString ++ Std.Format.nest 2 (nl ++ o.limitingRegion)))))
    rows := rows.push (table #v["work-cost","park-cost"] "source / work / park" (t.regions.map fun a =>
      (#v[a.workCost, a.parkCost], Std.Format.group (Std.Format.text ((a.source.map (Lean.privateToUserName · |>.toString)).getD "runtime") ++
        Std.Format.nest 2 (nl ++ a.work ++ nl ++ a.park)))))
  return Std.Format.joinSep rows.toList nl)

end Oria.Datapack
