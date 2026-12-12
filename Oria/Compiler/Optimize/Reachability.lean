module

public import Oria.IR.DP121.Program
import Lean.Util.SCC
import Std.Data.HashSet.Basic

namespace Oria.Optimize.Reachability

open Oria.Target.DP121

/-- Public paths and the two Minecraft tag targets are referenced outside DP121. -/
public def externallyNamed (id : Datapack.FunctionId) (directory : String) : Bool :=
  !decide (id.path.Internal directory) ||
    id.path.val == directory ++ "/load" || id.path.val == directory ++ "/tick"

/-- Follow public paths and extra runtime roots, stopping before traversing a
boundary's body. The structured edges include schedules, Execute and macro calls. -/
public def reachable (defs : Array ((kind : FunctionKind) × FunctionDef kind))
    (extra : List String := []) (cuts : Std.HashSet String := {})
    (directory : String := Datapack.internalDirectory #[]) : Std.HashSet String := Id.run do
  let mut edges : Std.HashMap String (List String) := {}
  let mut roots := extra
  for ⟨_, d⟩ in defs do
    let name := d.ref.id.render
    if externallyNamed d.ref.id directory then roots := name :: roots
    unless cuts.contains name do edges := edges.insert name (d.body.calls.map Prod.snd)
  let reached := Lean.SCC.scc roots (edges.getD · [])
  return Std.HashSet.ofList reached.flatten

/-- Sharing can redirect a call to a different workspace. Prune only
after the final physical references, including admission guards, are present. -/
public def run (defs : Array ((kind : FunctionKind) × FunctionDef kind))
    (directory : String := Datapack.internalDirectory #[]) :
    Array ((kind : FunctionKind) × FunctionDef kind) :=
  let live := reachable defs (directory := directory)
  defs.filter fun ⟨_, d⟩ => live.contains d.ref.id.render

end Oria.Optimize.Reachability
