import StationaryStates.Batch34

/-! The exact prefactor of the scalar exponential in B line 1600. -/
noncomputable section
namespace StationaryStates.Common

def cutPrefactor (d : ℕ) (M₀ : ℝ) (N : ℕ) : ℝ :=
  2 * (N : ℝ) * (4 * (N : ℝ) + 1)^d * M₀

theorem cut_prefactor_bounds (d : ℕ) (M₀ : ℝ) (hM : 0 ≤ M₀) (N : ℕ) :
    0 ≤ cutPrefactor d M₀ N ∧
    cutPrefactor d M₀ N ≤ (2 * (4 : ℝ)^d * M₀) * (1 + (N : ℝ))^(d+1) := by
  unfold cutPrefactor
  refine ⟨by positivity, ?_⟩
  have hbase : 4 * (N : ℝ) + 1 ≤ 4 * (1 + (N : ℝ)) := by linarith
  calc
    _ ≤ 2 * (1 + (N : ℝ)) * (4 * (1 + (N : ℝ)))^d * M₀ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hbase d)
          (by positivity) (by positivity)) hM
    _ = _ := by rw [mul_pow, pow_succ _ d]; ring

end StationaryStates.Common
