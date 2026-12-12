module

public import Oria.Datapack.Report
public import Oria.Compiler.Lower.DP121.Emit
public import Oria.Compiler.RegAlloc
public import Oria.IR.DP121.Program

namespace Oria.Lower.DP121

open Oria.Datapack Oria.Target.DP121

/-- Account for each surviving file under its emitting owner. Shared helpers are
charged once at their canonical retained identity. Allocation statistics come from
the checked plan before target tail layout. -/
public def profile {s : Oria.Program.ClosedProgram} {p : IR.Machine.Program s} {k : Nat}
    (config : Config) (plan : RegAlloc.Plan p k) (target : Program)
    (owners : Std.HashMap String Lean.Name) (task : Option Report.Task) : Report := Id.run do
  let mut stats : Std.HashMap Lean.Name Report.Source := {}
  for i in List.finRange (IR.Machine.signatures p.table s).length do
    let f := plan.functions.get i
    let name := s.members[IR.Machine.memberPosition p.table s i].source
    let mut sites := 0
    let mut words := 0
    let mut peak := 0
    for b in List.finRange (p.definitionAt i).layout.length do
      for saves in (f.blocks.get b).saved do
        unless saves.isEmpty do sites := sites + 1
        words := words + saves.size
        peak := max peak saves.size
    stats := stats.insert name ⟨name, 0, 0, f.slots, sites, words, peak, f.clobbers.cpop.toNat⟩
  let mut r : Report := {
    packNamespace := config.resourceNamespace.render
    registerBudget := config.registerBudget
    sliceBudget := config.sliceBudget
    functionCount := target.functions.size
    task }
  for ⟨kind, f⟩ in target.functions do
    let count := match f.body with | .plain lines => lines.size | .macro lines => lines.size
    r := {r with commands := r.commands + count}
    if !decide (f.ref.id.path.Internal config.directory) then r := {r with publicFunctions := r.publicFunctions + 1}
    else match kind with
      | .plain => r := {r with internalPlain := r.internalPlain + 1}
      | .macro _ => r := {r with internalMacro := r.internalMacro + 1}
    if let some source := owners[f.ref.id.render]?.bind (fun key => stats[key]?) then
      stats := stats.insert source.source {source with files := source.files+1, commands := source.commands+count}
    else r := {r with runtimeFiles := r.runtimeFiles + 1, runtimeCommands := r.runtimeCommands + count}
  return {r with sources := stats.toArray.map Prod.snd |>.qsort (fun x y =>
    x.commands > y.commands || x.commands == y.commands &&
      (x.slots > y.slots || x.slots == y.slots && x.source.lt y.source))}

end Oria.Lower.DP121
