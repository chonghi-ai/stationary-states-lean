import StationaryStates.Common.BalanceRadius

/-! Growth of the iterated scales. Two successive square-root steps
also bound the larger volume appearing in the error term. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (R : ℕ) (a : ℝ) (ha : 0 < a)

include ha

theorem balance_sqrt_step (i : ℕ) :
    Real.sqrt ((↑(i + 2*balanceLogRadius R a i):ℝ)+2) ≤
      Real.sqrt ((i:ℝ)+2) + balanceLogCost R a := by
  have hc := balanceLogCost_pos R a ha
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  push_cast
  nlinarith only [balanceLogRadius_sqrt R a ha i, Real.sq_sqrt (by positivity : 0 ≤ (i:ℝ)+2),
    sq_nonneg (balanceLogCost R a)]

theorem balance_sqrt_index (i k : ℕ) :
    Real.sqrt ((balanceIndex (balanceLogRadius R a) i k:ℝ)+2) ≤
      Real.sqrt ((i:ℝ)+2) + balanceLogCost R a * k := by
  induction k with
  | zero => simp [balanceIndex_zero]
  | succ k ih =>
    rw [balanceIndex_succ, Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact (balance_sqrt_step R a ha _).trans (add_le_add_left ih _)

theorem balance_volume_step (i : ℕ) :
    let L := balanceLogRadius R a
    let s := i + 2*L i
    ((latticeBox 1 (s + L s)).card : ℝ) ≤
      (2*(1 + 2*balanceLogCost R a)^2) * ((i:ℝ)+2) := by
  intro L s
  have hc := balanceLogCost_pos R a ha
  have hu : 1 ≤ Real.sqrt ((i:ℝ)+2) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hs := balance_sqrt_step R a ha i
  have hh : Real.sqrt ((↑(s + 2*L s):ℝ)+2) ≤
      (1 + 2*balanceLogCost R a)*Real.sqrt ((i:ℝ)+2) := by
    refine (balance_sqrt_step R a ha s).trans ?_
    change Real.sqrt ((s:ℝ)+2) ≤ _ at hs
    nlinarith only [hs, mul_le_mul_of_nonneg_left hu hc.le]
  have hk := pow_le_pow_left₀ (by positivity) hh 2
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)] at hk
  rw [latticeBox, card_latticeBall, pow_one]
  push_cast at hk ⊢
  linarith [Nat.cast_nonneg (α := ℝ) (L s)]

end StationaryStates.Common
