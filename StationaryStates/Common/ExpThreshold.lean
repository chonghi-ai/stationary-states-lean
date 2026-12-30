import StationaryStates.Common.FactorialBound

/-! The multiplicative threshold includes its endpoint. -/
namespace StationaryStates.Common

theorem scaled_power_exp_bound (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 0 ≤ x)
    (hcut : Real.exp 2 * x ≤ (k : ℝ)) :
    (Real.exp 1 * x / (k : ℝ))^k ≤ Real.exp (-(k : ℝ)) := by
  have hpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hbase : Real.exp 1 * x / (k : ℝ) ≤ Real.exp (-1) := by
    apply (div_le_iff₀ hpos).mpr
    calc
      _ = Real.exp (-1) * (Real.exp 2 * x) := by
        rw [← mul_assoc, ← Real.exp_add, show (-1 : ℝ) + 2 = 1 by norm_num]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcut (Real.exp_pos _).le
  refine (pow_le_pow_left₀ (by positivity) hbase k).trans_eq ?_
  rw [← Real.exp_nat_mul, mul_neg_one]

theorem factorial_ratio_exp_bound (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 0 ≤ x)
    (hcut : Real.exp 2 * x ≤ (k : ℝ)) :
    0 ≤ x^k / (k.factorial : ℝ) ∧ x^k / (k.factorial : ℝ) ≤ Real.exp (-(k : ℝ)) := by
  obtain ⟨h0, h1⟩ := factorial_ratio_bound k hk x hx
  exact ⟨h0, h1.trans (scaled_power_exp_bound k hk x hx hcut)⟩

end StationaryStates.Common
