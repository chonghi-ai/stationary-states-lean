import StationaryStates.Common.BalanceHarmonic

/-! The logarithmic choice in dimension one. A sixth power yields a
linear bound on the boundary weight after the scale iteration. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (R : ℕ) (a : ℝ) (ha : 0 < a)

def balanceLogRadius (i : ℕ) := R + 1 + ⌈4/a * Real.log ((i:ℝ)+2)⌉₊

def balanceLogCost := (R:ℝ)+2+24/a

theorem balanceLogRadius_lower (i : ℕ) : R+1 ≤ balanceLogRadius R a i :=
  Nat.le_add_right _ _

include ha

theorem balanceLogRadius_mono : Monotone (balanceLogRadius R a) := by
  intro i j hij
  apply Nat.add_le_add_left
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (by gcongr)) (by positivity))

theorem balanceLogCost_pos : 0 < balanceLogCost R a := by
  unfold balanceLogCost
  positivity

theorem balanceLogRadius_sixth (i : ℕ) :
    (balanceLogRadius R a i : ℝ) ≤ balanceLogCost R a * ((i:ℝ)+2)^(1/6:ℝ) := by
  let x := (i:ℝ)+2
  have hx : 1 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hp : 0 ≤ 4/a * Real.log x := mul_nonneg (by positivity) (Real.log_nonneg hx)
  have hh := Nat.ceil_lt_add_one hp
  have ht := Real.log_le_rpow_div (zero_le_one.trans hx) (show (0:ℝ) < 1/6 by norm_num)
  have hu := Real.one_le_rpow hx (show (0:ℝ) ≤ 1/6 by norm_num)
  unfold balanceLogRadius balanceLogCost
  push_cast
  change (R:ℝ)+1+(⌈4/a * Real.log x⌉₊:ℝ) ≤ ((R:ℝ)+2+24/a)*x^(1/6:ℝ)
  have hs : 24/a = 6*(4/a) := by ring
  rw [hs]
  linarith only [hh, mul_le_mul_of_nonneg_left ht (show 0 ≤ 4/a by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ (R:ℝ)+2 by positivity)]

theorem balanceLogRadius_sqrt (i : ℕ) :
    (balanceLogRadius R a i : ℝ) ≤ balanceLogCost R a * Real.sqrt ((i:ℝ)+2) := by
  rw [Real.sqrt_eq_rpow]
  exact (balanceLogRadius_sixth R a ha i).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by norm_num)) (balanceLogCost_pos R a ha).le)

theorem balanceLogRadius_cube (i : ℕ) :
    (balanceLogRadius R a i : ℝ)^3 ≤ balanceLogCost R a ^ 3 * Real.sqrt ((i:ℝ)+2) := by
  have h := pow_le_pow_left₀ (by positivity) (balanceLogRadius_sixth R a ha i) 3
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show ((1/6:ℝ)*(3:ℕ)) = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at h
  exact h

theorem balanceLogRadius_exp (i : ℕ) :
    Real.exp (-(3*a/4)*(balanceLogRadius R a i:ℝ)) * ((i:ℝ)+2)^3 ≤ 1 := by
  let x := (i:ℝ)+2
  have hl : 4/a * Real.log x ≤ (balanceLogRadius R a i:ℝ) :=
    (Nat.le_ceil _).trans (by unfold balanceLogRadius; push_cast; unfold x; linarith)
  have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3*a/4 by positivity)
  rw [← mul_assoc, show 3*a/4*(4/a) = 3 by field_simp] at hh
  have he : ((i:ℝ)+2)^3 = Real.exp (3*Real.log x) := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by unfold x; positivity)]
  rw [he, ← Real.exp_add, Real.exp_le_one_iff]
  linarith

end StationaryStates.Common
