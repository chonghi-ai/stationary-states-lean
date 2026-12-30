import StationaryStates.Common.CutWeighted

/-! Uniform smallness of the weighted factorial term, B lines 1583–1589 and 1594–1602. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

theorem cut_uniform_decay (d r : ℕ) (M₀ : ℝ) (hM : 2 ≤ M₀) (p ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u ∈ Set.Icc (0 : ℝ) (cutWindow d M₀ N),
      0 ≤ (N : ℝ)^p * cutPrefactor d M₀ N *
        boundaryWeight d (logCutoff N) M₀ u (cutSteps r N) ∧
      (N : ℝ)^p * cutPrefactor d M₀ N *
        boundaryWeight d (logCutoff N) M₀ u (cutSteps r N) ≤
        (N : ℝ)^p * cutPrefactor d M₀ N * cutExp N ∧
      (N : ℝ)^p * cutPrefactor d M₀ N * cutExp N < ε := by
  have hM0 : 0 ≤ M₀ := by linarith only [hM]
  have hsmall := (cut_weighted_exp_decay d M₀ hM0 p).eventually (gt_mem_nhds hε)
  filter_upwards [cut_remainder_uniform d r M₀ hM, hsmall] with N hw hs
  have hfac : 0 ≤ (N : ℝ)^p * cutPrefactor d M₀ N :=
    mul_nonneg (by positivity) (cut_prefactor_bounds d M₀ hM0 N).1
  intro u hu
  obtain ⟨h0, h1, h2, h3⟩ := hw.2.2 u hu
  exact ⟨mul_nonneg hfac h0, mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) hfac, hs⟩

end StationaryStates.Common
