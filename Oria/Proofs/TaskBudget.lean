module

import Oria.Effect.Labels
import Oria.Compiler.Lower.DP121.Cost

namespace Oria.Proofs.TaskBudget

open Oria.Lower.DP121

/-- The cheaper suffix, its credit instruction (if emitted), and all the returned
fuel fit in the original maximum. The suffix may already include nested credits. -/
theorem refund_fits {upper chosen actual : Nat} (branch : chosen ≤ upper) (fits : actual ≤ chosen) :
    actual + (if Cost.refund upper chosen > 0 then 1 else 0) + Cost.refund upper chosen ≤ upper := by
  unfold Cost.refund
  split <;> omega

/-- Returning unused credit preserves the parking reserve. Fuel also stays below
its pre-admission value, so a credit cannot overflow the signed score. -/
theorem refund_preserves_reserve {available fuel reserve charged actual credit : Nat}
    (space : fuel + reserve ≤ available) (admitted : charged ≤ fuel) (bound : actual + credit ≤ charged) :
    fuel - charged + credit + reserve ≤ available - actual ∧ fuel - charged + credit ≤ fuel := by
  omega

/-- Precharging an upper bound preserves the credit reserved for parking. -/
theorem charge_preserves_reserve {available fuel reserve charged actual : Nat}
    (space : fuel + reserve ≤ available) (admitted : charged ≤ fuel) (bound : actual ≤ charged) :
    fuel - charged + reserve ≤ available - actual := by omega

/-- The parking path fits even when no work credit remains. -/
theorem parking_fits {available fuel reserve parking : Nat}
    (space : fuel + reserve ≤ available) (bound : parking ≤ reserve) : parking ≤ available := by omega

/-- The slice starts with its bootstrap and parking costs accounted for. -/
theorem initial_reserve {budget bootstrap reserve : Nat} (fits : bootstrap + reserve ≤ budget) :
    budget - bootstrap - reserve + reserve ≤ budget - bootstrap := by omega

/-- A whole callback fits if the measured segments respect their native bounds and
the admitted charges fit between the bootstrap and parking reserves. -/
theorem callback_fits (regions : List (Nat × Nat)) {start boot stop reserve budget : Nat}
    (bound : ∀ r ∈ regions, r.1 ≤ r.2) (hb : start ≤ boot) (hr : stop ≤ reserve)
    (admitted : boot + (regions.map Prod.snd).sum + reserve ≤ budget) :
    start + (regions.map Prod.fst).sum + stop ≤ budget := by
  suffices h : (regions.map Prod.fst).sum ≤ (regions.map Prod.snd).sum by omega
  clear admitted
  induction regions with
  | nil => simp
  | cons r rs ih =>
    exact Nat.add_le_add (bound r (by simp)) (ih fun x hx => bound x (by simp [hx]))

/-- The scheduler's fixed shares leave enough for the whole callback. -/
theorem round_fits (slices : List Nat) {budget driver : Nat}
    (overhead : driver ≤ budget)
    (bounded : ∀ cost ∈ slices, cost ≤ (budget - driver) / slices.length) :
    driver + slices.sum ≤ budget := by
  have total (xs : List Nat) (q : Nat) (le : ∀ cost ∈ xs, cost ≤ q) :
      xs.sum ≤ q * xs.length := by
    induction xs with
    | nil => simp
    | cons cost rest ih =>
      simpa [Nat.mul_succ, Nat.add_comm] using
        Nat.add_le_add (le cost (by simp)) (ih fun c hc => le c (by simp [hc]))
  have spends := Nat.le_trans (total slices _ bounded) (Nat.div_mul_le_self _ _)
  omega

/-- At the full-round minimum, every due slot receives at least the largest slice minimum. -/
theorem full_round_progress {budget driver capacity due minimum : Nat}
    (fits : driver + capacity * minimum ≤ budget) (positive : 0 < due) (slots : due ≤ capacity) :
    minimum ≤ (budget - driver) / due := by
  apply (Nat.le_div_iff_mul_le positive).2
  have room : capacity * minimum ≤ budget - driver := by omega
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right minimum slots) room

/-- Recovering from Failure leaves the suspension contract intact. -/
theorem recovery_preserves_suspension (g : Oria.Grade) : g.handled.canSuspend = g.canSuspend := by
  simp [Oria.Grade.handled, Oria.Grade.canSuspend, Oria.Grade.failure]

end Oria.Proofs.TaskBudget
