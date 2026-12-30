import StationaryStates.Common.CutExp
import StationaryStates.Common.CutPrefactor

/-! Decay with the full coefficient of the exponential term of B, line 1600. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

theorem cut_weighted_exp_decay (d : ℕ) (M₀ : ℝ) (hM : 0 ≤ M₀) (p : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)^p * cutPrefactor d M₀ N * cutExp N) atTop (𝓝 0) := by
  have h := (cut_exp_poly_decay p (d+1)).const_mul (2 * (4 : ℝ)^d * M₀)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards with N
    exact mul_nonneg (mul_nonneg (by positivity) (cut_prefactor_bounds d M₀ hM N).1)
      (Real.exp_pos _).le
  · filter_upwards with N
    calc
      _ ≤ (N : ℝ)^p * ((2 * (4 : ℝ)^d * M₀) * (1 + (N : ℝ))^(d+1)) * cutExp N :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (cut_prefactor_bounds d M₀ hM N).2 (by positivity))
          (Real.exp_pos _).le
      _ = _ := by ring

end StationaryStates.Common
