module

public import Oria.IR.DP121.Syntax
import Init.Data.Vector.OfFn

namespace Oria.Lower.DP121

open Oria.Target.DP121

/-- Bounded ordinary homes, four working registers, and two return registers. -/
public structure Layout (k : Nat) where
  private mk ::
  registers : Vector Score k
  scratch : Vector Score 4
  results : Vector Score 2
  unique : (registers.toList ++ scratch.toList ++ results.toList).Nodup
  ordinary : ∀ s ∈ registers.toList ++ scratch.toList ++ results.toList, s.holder.isOrdinary = true

namespace Layout

/-- Scratch holders for the two independently decoded sides of a native NBT transfer. -/
public def nbtAddress (index : Nat) : ScoreHolder :=
  .ofToken (if index == 0 then "#nbt_addr0" else "#nbt_addr1") (by split <;> decide)

private def generated (objective : Oria.Command.Objective) (stem : String) (n : Nat) :
    Except Diagnostic (Vector Score n) :=
  Vector.ofFnM fun i => do
    let token ← Oria.Command.SyntaxToken.parse ("#" ++ stem ++ toString i.val)
    pure ⟨← ScoreHolder.checked token, objective⟩

public def allocate (objective : Oria.Command.Objective) (k : Nat) :
    Except Diagnostic (Layout k) := do
  let registers ← generated objective "r" k
  let scratch ← generated objective "s" 4
  let results ← generated objective "ret" 2
  if unique : (registers.toList ++ scratch.toList ++ results.toList).Nodup then
    if ordinary : ∀ s ∈ registers.toList ++ scratch.toList ++ results.toList, s.holder.isOrdinary = true then
      pure ⟨registers, scratch, results, unique, ordinary⟩
    else throw (.invalidCommandToken "reserved register bank name")
  else throw (.invalidCommandToken "generated scoreboard register bank")

public theorem register_ne_scratch {k : Nat} (layout : Layout k) (r : Fin k) (t : Fin 4) :
    layout.registers[r] ≠ layout.scratch[t] := by
  have disjoint := (List.nodup_append.mp (List.nodup_append.mp layout.unique).1).2.2
  exact disjoint _ (by simp) _ (by simp)

public theorem register_ne_result {k : Nat} (layout : Layout k) (r : Fin k) (v : Fin 2) :
    layout.registers[r] ≠ layout.results[v] := by
  have disjoint := (List.nodup_append.mp layout.unique).2.2
  exact disjoint _ (by simp) _ (by simp)

/-- All three allocated banks are disjoint from every pool entry in the native score space. -/
public theorem pooled_separate {k} (l : Layout k) (s : Score) (v : Int32)
    (member : s ∈ l.registers.toList ++ l.scratch.toList ++ l.results.toList) :
    (ScoreHolder.pooled v).text ≠ s.holder.text := by
  have ordinary := l.ordinary s member
  cases h : s.holder with
  | ordinary tok ok => exact ScoreHolder.pooled_ne_ordinary v tok ok
  | pooled _ => simp [h, ScoreHolder.isOrdinary] at ordinary
  | managed _ _ => simp [h, ScoreHolder.isOrdinary] at ordinary

/-- Managed scalar addresses are disjoint from all ordinary, working and result registers. -/
public theorem managed_separate {k} (l : Layout k) (s : Score) (ns : Datapack.ResourceNamespace) (key : IR.Score.Key)
    (member : s ∈ l.registers.toList ++ l.scratch.toList ++ l.results.toList) :
    (ScoreHolder.managed ns key).text ≠ s.holder.text := by
  have ordinary := l.ordinary s member
  cases h : s.holder with
  | ordinary tok ok => exact ScoreHolder.managed_ne_ordinary ns key tok ok
  | pooled _ => simp [h, ScoreHolder.isOrdinary] at ordinary
  | managed _ _ => simp [h, ScoreHolder.isOrdinary] at ordinary

end Layout
end Oria.Lower.DP121
