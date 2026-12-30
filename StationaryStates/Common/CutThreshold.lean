import StationaryStates.Common.CutSteps
import StationaryStates.Common.CutWindow

/-! Both forms of the threshold in B lines 1595–1597. -/
open Filter
noncomputable section
namespace StationaryStates.Common

theorem cut_window_threshold (d r : ℕ) (M₀ : ℝ) (hM : 2 ≤ M₀) :
    ∀ᶠ N : ℕ in atTop,
      cutWindow d M₀ N ≤ (cutSteps r N : ℝ) /
        (Real.exp 2 * M₀ * (4 * (logCutoff N : ℝ) + 1)^d) ∧
      Real.exp 2 * (4 * (logCutoff N : ℝ) + 1)^d * M₀ * cutWindow d M₀ N ≤
        (cutSteps r N : ℝ) := by
  filter_upwards [cut_steps_eventually r, cut_geometry_bound d] with N hk hg
  obtain ⟨_, _, hm, _, _, _, hfloor, _⟩ := hk
  have hm0 : 0 < (logCutoff N : ℝ) := by exact_mod_cast (show 0 < logCutoff N from hm)
  have hM0 : 0 < M₀ := by linarith only [hM]
  have hden : 4 * (logCutoff N : ℝ) * (Real.exp 2 * M₀ * (4 * (logCutoff N : ℝ) + 1)^d)
      ≤ cutConstant d M₀ * (Real.log (N : ℝ))^(2*d+2) := by
    unfold cutConstant
    linarith only [mul_le_mul_of_nonneg_left (hg.1.trans hg.2)
      (show 0 ≤ Real.exp 2 * M₀ by positivity)]
  suffices h : cutWindow d M₀ N ≤ (cutSteps r N : ℝ) /
      (Real.exp 2 * M₀ * (4 * (logCutoff N : ℝ) + 1)^d) from
    ⟨h, (boundary_threshold_iff d (logCutoff N) (cutSteps r N) M₀
      (cutWindow d M₀ N) hM0).mpr h⟩
  calc
    _ ≤ (N : ℝ) / (4 * (logCutoff N : ℝ)) /
        (Real.exp 2 * M₀ * (4 * (logCutoff N : ℝ) + 1)^d) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
    _ ≤ _ := div_le_div_of_nonneg_right hfloor (by positivity)

end StationaryStates.Common
