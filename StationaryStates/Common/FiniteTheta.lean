import StationaryStates.Common.CutTheta

/-! B lines 713–714 and 1600. A finite cutoff leaves a positive exponential term. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

theorem cut_theta_finite_reduction (d R : ℕ) (hd : 1 ≤ d) (M₀ : ℝ) (hM : 2 ≤ M₀) :
    ∀ᶠ N : ℕ in atTop, R < logCutoff N ∧ cutoffWeight R M₀ (logCutoff N) = 0 ∧
      shellD2 d N (logCutoff N) (cutoffWeight R M₀) = 0 ∧
      cutTheta d M₀ (cutoffWeight R M₀) N = cutPrefactor d M₀ N * cutExp N ∧
      0 < cutTheta d M₀ (cutoffWeight R M₀) N := by
  have hM0 : 0 < M₀ := by linarith only [hM]
  filter_upwards [log_finite_eventually d R hd M₀ hM0.le, eventually_ge_atTop 1] with N hz hN
  have hN0 : 0 < N := hN
  have heq : cutTheta d M₀ (cutoffWeight R M₀) N = cutPrefactor d M₀ N * cutExp N := by
    unfold cutTheta cutPrefactor
    rw [hz.2.1, hz.2.2]
    ring
  refine ⟨hz.1, hz.2.1, hz.2.2, heq, ?_⟩
  rw [heq]
  unfold cutPrefactor cutExp
  positivity

theorem cut_theta_finite_decay (d R : ℕ) (hd : 1 ≤ d) (M₀ : ℝ) (hM : 2 ≤ M₀) (p : ℝ) :
    (∀ N : ℕ, Summable (shellTailTerm d N (logCutoff N) (cutoffWeight R M₀)) ∧
      0 ≤ cutTheta d M₀ (cutoffWeight R M₀) N) ∧
    Tendsto (fun N : ℕ => (N : ℝ)^p * cutTheta d M₀ (cutoffWeight R M₀) N) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M₀ := by linarith only [hM]
  have he := cutoffWeight_nonneg R M₀ hM0
  constructor
  · intro N
    have hs := shellTailTerm_summable d N (logCutoff N) (cutoffWeight R M₀) he
      (cutoffWeight_moment d R M₀)
    have hD : 0 ≤ shellD2 d N (logCutoff N) (cutoffWeight R M₀) :=
      hs.hasSum.nonneg (shellTailTerm_nonneg d N (logCutoff N) _ he)
    have hl := he (logCutoff N)
    refine ⟨hs, ?_⟩
    unfold cutTheta cutExp
    positivity
  · refine (cut_weighted_exp_decay d M₀ hM0 p).congr' ?_
    filter_upwards [cut_theta_finite_reduction d R hd M₀ hM] with N h
    rw [h.2.2.2.1, mul_assoc]

end StationaryStates.Common
