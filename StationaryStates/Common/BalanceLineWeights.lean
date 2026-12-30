import StationaryStates.Common.BalanceGrowth

/-! In dimension one the weight grows at most linearly in the
iteration number, so its reciprocal series diverges. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (R : ℕ) (a : ℝ) (ha : 0 < a)

theorem balanceBoundary_line (i l : ℕ) : (balanceBoundary 1 i l).card = 4*l := by
  rw [balanceBoundary_card, pow_one, pow_one]
  omega

theorem balanceWeight_cube (i l : ℕ) (hl : 1 ≤ l) :
    balanceWeight 1 i l ≤ 36*(l:ℝ)^3 := by
  rw [balanceWeight, balanceBoundary_line]
  push_cast
  have h : (1:ℝ) ≤ l := by exact_mod_cast hl
  calc
    _ ≤ 4*(l:ℝ)*(3*(l:ℝ))^(2*1) := by
      gcongr
      linarith
    _ = _ := by ring

include ha

theorem balance_line_weight_bound (i k : ℕ) :
    scaleWeights 1 (balanceLogRadius R a) i k ≤
      36 * balanceLogCost R a^3 * (Real.sqrt ((i:ℝ)+2) + balanceLogCost R a) * ((k:ℝ)+1) := by
  let n := balanceIndex (balanceLogRadius R a) i k
  have hl : 1 ≤ balanceLogRadius R a n := le_trans (by omega : 1 ≤ R+1)
    (balanceLogRadius_lower R a n)
  have hc := balanceLogCost_pos R a ha
  calc
    _ ≤ 36*(balanceLogRadius R a n:ℝ)^3 := balanceWeight_cube n _ hl
    _ ≤ 36*(balanceLogCost R a^3 * Real.sqrt ((n:ℝ)+2)) :=
      mul_le_mul_of_nonneg_left (balanceLogRadius_cube R a ha n) (by norm_num)
    _ ≤ 36 * balanceLogCost R a^3 * (Real.sqrt ((i:ℝ)+2) + balanceLogCost R a * k) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (balance_sqrt_index R a ha i k) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc (36*balanceLogCost R a^3)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [show 0 ≤ Real.sqrt ((i:ℝ)+2)*(k:ℝ) by positivity]

theorem balance_line_diverges (i : ℕ) :
    ¬ Summable (fun k => (scaleWeights 1 (balanceLogRadius R a) i k)⁻¹) := by
  apply balance_reciprocal_diverges _ _ _ (balance_line_weight_bound R a ha i)
  intro k
  exact balanceWeight_pos _ _ _ le_rfl
    ((show 1 ≤ R+1 by omega).trans (balanceLogRadius_lower R a _))

end StationaryStates.Common
