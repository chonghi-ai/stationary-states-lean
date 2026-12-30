import StationaryStates.Batch31

/-! Lower bound on k! and the resulting quotient, using one term of exp(k). -/
namespace StationaryStates.Common

theorem factorial_exp_lower (k : ℕ) :
    ((k : ℝ) / Real.exp 1)^k ≤ (k.factorial : ℝ) := by
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k)
  rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _), mul_comm (k.factorial : ℝ)]
  exact h

theorem factorial_ratio_bound (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ x^k / (k.factorial : ℝ) ∧
    x^k / (k.factorial : ℝ) ≤ (Real.exp 1 * x / (k : ℝ))^k := by
  have hpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ x^k / ((k : ℝ) / Real.exp 1)^k :=
      div_le_div_of_nonneg_left (pow_nonneg hx k) (by positivity) (factorial_exp_lower k)
    _ = _ := by rw [← div_pow, div_div_eq_mul_div, mul_comm x]

end StationaryStates.Common
