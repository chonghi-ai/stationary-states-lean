import StationaryStates.Common.CutThreshold

/-! A common upper bound on the entire B time window, independent of r and u. -/
open Filter
noncomputable section
namespace StationaryStates.Common

theorem cut_remainder_uniform (d r : ℕ) (M₀ : ℝ) (hM : 2 ≤ M₀) :
    ∀ᶠ N : ℕ in atTop, 0 < cutWindow d M₀ N ∧ cutWindow d M₀ N ≤ (N : ℝ) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) (cutWindow d M₀ N),
        0 ≤ boundaryWeight d (logCutoff N) M₀ u (cutSteps r N) ∧
        boundaryWeight d (logCutoff N) M₀ u (cutSteps r N) ≤
          boundaryWeight d (logCutoff N) M₀ (cutWindow d M₀ N) (cutSteps r N) ∧
        boundaryWeight d (logCutoff N) M₀ (cutWindow d M₀ N) (cutSteps r N) ≤
          Real.exp (-(cutSteps r N : ℝ)) ∧
        Real.exp (-(cutSteps r N : ℝ)) ≤ Real.exp (-((N : ℝ) / (8 * (Real.log (N : ℝ))^2))) := by
  filter_upwards [cut_steps_eventually r, cut_window_bounds d M₀ hM,
    cut_window_threshold d r M₀ hM] with N hk hw ht
  obtain ⟨_, _, _, _, _, hk1, hfloor, hlog⟩ := hk
  refine ⟨hw.2.1, hw.2.2, ?_⟩
  intro u hu
  obtain ⟨h0, h1, h2⟩ := boundary_weight_exp_bound d (logCutoff N) (cutSteps r N)
    hk1 M₀ u (cutWindow d M₀ N) (by linarith only [hM]) hu.1 hu.2 ht.2
  exact ⟨h0, h1, h2, Real.exp_le_exp.mpr (neg_le_neg (hlog.trans hfloor))⟩

end StationaryStates.Common
