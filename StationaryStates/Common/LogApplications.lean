import StationaryStates.Common.LogWeightDecay

/-! The two weights from Batch 29, with their respective assumptions. -/
open Filter Topology
namespace StationaryStates.Common

theorem log_envelope_decay (d : ℕ) (hd : 1 ≤ d) (C c θ : ℝ)
    (hC : 0 < C) (hc : 0 < c) (hθ : 0 ≤ θ) (p : ℝ) (q : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ)^p * (1 + (N : ℝ))^q *
      expEnvelope d C c θ (logCutoff N)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)^p * (1 + (N : ℝ))^q *
      shellD2 d N (logCutoff N) (expEnvelope d C c θ)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := expEnvelope_bound d C c θ hC hc
  exact log_weight_decay d hd K c hK hc (expEnvelope d C c θ)
    (expEnvelope_nonneg d C c θ hC hc hθ) hb p q

/-- At equality only the strict tail vanishes in general. -/
theorem log_finite_boundary (d N R : ℕ) (hd : 1 ≤ d) (M₀ : ℝ) (hM : 0 ≤ M₀)
    (hR : R ≤ logCutoff N) :
    shellD2 d N (logCutoff N) (cutoffWeight R M₀) = 0 ∧
    cutoffWeight R M₀ (logCutoff N) = if logCutoff N = R then 2 * M₀ else 0 := by
  have hz := cutoff_far_tail_zero d N (logCutoff N) R hd hR M₀ 0 (fun _ => 0)
    hM le_rfl (fun _ => le_rfl) (by simp)
  refine ⟨hz.1.tsum_eq, ?_⟩
  unfold cutoffWeight
  simp only [show logCutoff N ≤ R ↔ logCutoff N = R by omega]

theorem log_finite_eventually (d R : ℕ) (hd : 1 ≤ d) (M₀ : ℝ) (hM : 0 ≤ M₀) :
    ∀ᶠ N : ℕ in atTop, R < logCutoff N ∧ cutoffWeight R M₀ (logCutoff N) = 0 ∧
      shellD2 d N (logCutoff N) (cutoffWeight R M₀) = 0 := by
  filter_upwards [logCutoff_tendsto.eventually (eventually_gt_atTop R)] with N hR
  obtain ⟨htail, hval⟩ := log_finite_boundary d N R hd M₀ hM hR.le
  exact ⟨hR, hval.trans (if_neg (ne_of_gt hR)), htail⟩

theorem log_finite_decay (d R : ℕ) (hd : 1 ≤ d) (M₀ : ℝ) (hM : 0 ≤ M₀) (p : ℝ) (q : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ)^p * (1 + (N : ℝ))^q *
      cutoffWeight R M₀ (logCutoff N)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)^p * (1 + (N : ℝ))^q *
      shellD2 d N (logCutoff N) (cutoffWeight R M₀)) atTop (𝓝 0) := by
  have hz := log_finite_eventually d R hd M₀ hM
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [hz] with N h
    rw [h.2.1, mul_zero]
  · apply tendsto_const_nhds.congr'
    filter_upwards [hz] with N h
    rw [h.2.2, mul_zero]

end StationaryStates.Common
