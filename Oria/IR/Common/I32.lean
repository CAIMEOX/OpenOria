module

namespace Oria.I32

/--
Native scoreboard division rounds toward negative infinity, fails for a zero divisor,
and wraps the signed overflow case `MIN / -1` to `MIN`.
-/
@[expose] public def divide (left right : Int32) : Option Int32 :=
  if right = 0 then none
  else
    let quotient := left / right
    let remainder := left % right
    some (if remainder ≠ 0 ∧ ((left < 0) ≠ (right < 0)) then quotient - 1 else quotient)

@[simp] public theorem divide_zero (value : Int32) : divide value 0 = none := by
  simp [divide]

/-- A zero divisor is the sole native arithmetic failure. -/
public theorem divide_eq_none (left right : Int32) : divide left right = none ↔ right = 0 := by
  simp [divide]

@[simp] public theorem divide_one (value : Int32) : divide value 1 = some value := by
  simp [divide]

/-- With a positive divisor, native floor division is Euclidean division on the signed
representatives, followed by the usual I32 conversion. -/
public theorem divide_pos (a b : Int32) (positive : 0 < b.toInt) :
    divide a b = some (Int32.ofInt (a.toInt / b.toInt)) := by
  have nz : b ≠ 0 := by intro h; subst b; simp [Int32.toInt_zero] at positive
  have sign : (b < 0) = False := propext (iff_false_intro (by
    simpa [Int32.lt_iff_toInt_lt, Int32.toInt_zero] using (Int.not_lt.mpr (Int.le_of_lt positive))))
  have truncated : a / b = Int32.ofInt (a.toInt.tdiv b.toInt) := by
    apply Int32.toInt.inj
    simp [Int32.size]
  have rem : a % b = 0 ↔ b.toInt ∣ a.toInt := by
    rw [← Int32.toInt_inj, Int32.toInt_mod, Int32.toInt_zero, Int.dvd_iff_tmod_eq_zero]
  have correction : (a % b ≠ 0 ∧ ((a < 0) ≠ (b < 0))) ↔ ¬ (0 ≤ a.toInt ∨ b.toInt ∣ a.toInt) := by
    simp [ne_eq, rem, sign, Int32.lt_iff_toInt_lt, Int32.toInt_zero, Int.not_le, and_comm]
  rw [divide, ite_eq_right nz]
  dsimp only
  rw [truncated, Int.tdiv_eq_ediv]
  by_cases h : 0 ≤ a.toInt ∨ b.toInt ∣ a.toInt
  · rw [ite_eq_right (fun hc => correction.mp hc h), ite_eq_left h, Int.add_zero]
  · have sb : Int.sign b.toInt = 1 := by
      have positiveSign (z : Int) (pos : 0 < z) : Int.sign z = 1 := by
        cases z with
        | ofNat n => cases n with | zero => exact (Int.lt_irrefl 0 pos).elim | succ n => rfl
        | negSucc n => omega
      exact positiveSign _ positive
    rw [ite_eq_left (correction.mpr h), ite_eq_right h, sb]
    simp

/-- Java scoreboard remainder. A nonzero result has the sign of the divisor. -/
@[expose] public def modulo (left right : Int32) : Option Int32 :=
  if right = 0 then none else some (.ofInt (left.toInt.fmod right.toInt))

/-- A zero divisor takes the Failure exit. -/
@[simp] public theorem modulo_zero (x : Int32) : modulo x 0 = none := by simp [modulo]

/-- A nonzero divisor always produces a remainder. -/
public theorem modulo_eq_none (x y : Int32) : modulo x y = none ↔ y = 0 := by simp [modulo]

/-- For positive divisors the signed remainder is Euclidean. -/
public theorem modulo_pos (x y : Int32) (hy : 0 < y.toInt) :
    modulo x y = some (.ofInt (x.toInt % y.toInt)) := by
  have nz : y ≠ 0 := by intro h; subst y; simp [Int32.toInt_zero] at hy
  simp [modulo, nz, Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hy)]

/-- Remainder by one always succeeds with zero. -/
@[simp] public theorem modulo_one (x : Int32) : modulo x 1 = some 0 := by
  rw [modulo_pos _ _ (by decide)]
  simp

end Oria.I32
