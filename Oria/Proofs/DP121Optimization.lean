module

import Oria.Compiler.Optimize.MacroArguments
import Oria.Compiler.Optimize.Reachability
import Oria.Compiler.Lower.DP121.Metering
meta import Oria.Compiler.Optimize.MacroArguments
meta import Oria.Compiler.Optimize.Reachability
meta import Oria.Compiler.Lower.DP121.Metering

namespace Oria.Proofs.DP121Optimization

open Oria.Target.DP121 Oria.Lower.DP121

private def objective : Oria.Command.Objective := .ofString "opt.oria"
private def pointer : Score := ⟨.ofToken "#r1", objective⟩
private def address : Score := ⟨Layout.nbtAddress 0, objective⟩
private def other : Score := ⟨.ofToken "#r2", objective⟩
private def fuel : Score := ⟨.ofToken "#task.fuel", objective⟩
private def workspace : Workspace := ⟨.ofString "opt:runtime", none⟩
private def argument : StoragePath := ⟨workspace.storage, (Nbt.Path.key "macro").field "p0"⟩

private def function (path : Datapack.ResourcePath) : FunctionRef .plain :=
  .ofId (.ofParts (.ofString "opt") path)

private def plain (ref : FunctionRef .plain) (body : Array (Command .plain)) : PackedFunction :=
  ⟨.plain, ⟨ref, .plain body⟩⟩

private def run := function "run"
private def work := function "zz_oria/work"
private def park := function "zz_oria/park"
private def helper := function "zz_oria/helper"

-- Only a surviving address *and* a surviving macro argument permit dropping
-- all three commands. Overwriting p0 alone requires just the last store.
private def repeated (between : Command .plain) (op : Oria.Command.ScoreOp := .subtract) : Nat :=
  let prepare (operation : Oria.Command.ScoreOp) : Array (Command .plain) := #[
    Command.scoreboard (.set address (-1)),
    .scoreboard (.operation address operation pointer),
    .data (.setFromScore argument address)]
  let body := prepare .subtract ++ #[between] ++ prepare op ++ #[.returnValue 0]
  match Optimize.MacroArguments.run workspace #[plain run body] with
  | #[⟨.plain, ⟨_, .plain commands⟩⟩] => commands.size
  | _ => 0

#guard repeated (.scoreboard (.set other 2)) == 5
#guard repeated (.scoreboard (.set pointer 2)) == 8
#guard repeated (.scoreboard (.operation other .swap pointer)) == 8
#guard repeated (.store .success (.score address) (.scoreboard (.get other))) == 8
#guard repeated (.when .positive (.matches other (.exact 1)) (.scoreboard (.set pointer 0))) == 8
#guard repeated (.when .positive (.matches other (.exact 1)) .returnFail) == 5
#guard repeated (.scoreboard (.get pointer)) .add == 8
#guard repeated (.function helper) == 8
#guard repeated (.data (.remove argument)) == 6

-- A scheduled continuation is live. A disconnected recursive component is dead.
private def retained : List String :=
  let tick := function "zz_oria/tick"
  let loop := function "zz_oria/loop"
  let defs := #[plain run #[.schedule work], plain work #[.returnValue 0],
    plain tick #[.function helper], plain helper #[.returnValue 0],
    plain loop #[.returnRun (.function loop)]]
  (Optimize.Reachability.run defs).toList.map fun ⟨_, d⟩ => d.ref.id.render

#guard retained == ["opt:run", "opt:zz_oria/work", "opt:zz_oria/tick", "opt:zz_oria/helper"]

-- Encode a guard with two different suffix lengths and inspect the rebate's
-- actual placement after the same cost analysis used by both schedulers.
private def creditSites (shortJump shared : Bool) : Except Diagnostic (List (String × Int32)) := do
  let long := (Array.replicate 8 (Command.scoreboard (.get pointer))).push (.returnValue 0)
  let short := #[Command.returnValue 0]
  let branch := Command.when .positive (.matches pointer (.exact 1)) (.returnRun (.function helper))
  let start := function "zz_oria/start"
  let unmetered := if shortJump then helper else work
  let defs := #[plain start #[.returnRun (.function work)],
    plain work (#[branch] ++ if shortJump then long else short),
    plain helper (if shortJump then short else long), plain park short,
    plain run (if shared then #[.function unmetered] else short)]
  let boundaries : Array TaskBoundary := #[⟨start, park, 0⟩]
  let cuts := Metering.cuts boundaries
  let (costs, credits) ← Cost.analyze defs cuts (Metering.roots boundaries)
  let regions ← Metering.priceRegions boundaries {} costs
  let result ← Metering.install objective defs regions cuts credits
  return result.toList.flatMap fun
    | ⟨.plain, ⟨ref, .plain body⟩⟩ => body.toList.filterMap fun
        | .scoreboard (.add dst n _) => if dst == fuel then some (ref.id.render, n) else none
        | _ => none
    | _ => []

#guard (creditSites true false).toOption == some [("opt:zz_oria/helper", 6)]
#guard (creditSites true true).toOption == some []
#guard (creditSites false false).toOption == some [("opt:zz_oria/work", 8)]
#guard (creditSites false true).toOption == some []

end Oria.Proofs.DP121Optimization
