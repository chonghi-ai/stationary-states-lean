import StationaryStates.Common.BulkDelta
import StationaryStates.Common.CutTheta

/-! Each manuscript may use its own envelope parameters. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

theorem bulk_delta_envelope (d : ℕ) (hd : 1 ≤ d) (M₀ t₀ : ℝ) (hM : 2 ≤ M₀) (ht : 1 ≤ t₀)
    (C c θ : ℝ) (hC : 0 < C) (hc : 0 < c) (hθ : 0 ≤ θ) (p : ℝ) :
    (∀ n : ℕ, Summable (shellTailTerm d n (logCutoff n) (expEnvelope d C c θ)) ∧
      0 ≤ bulkDelta d M₀ t₀ (expEnvelope d C c θ) n) ∧
    Tendsto (fun n : ℕ => (n : ℝ)^p * bulkDelta d M₀ t₀ (expEnvelope d C c θ) n)
      atTop (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := expEnvelope_bound d C c θ hC hc
  exact bulk_delta_decay d hd M₀ t₀ hM ht K c hK hc (expEnvelope d C c θ)
    (expEnvelope_nonneg d C c θ hC hc hθ) hb p

theorem cut_theta_envelope (d : ℕ) (hd : 1 ≤ d) (M₀ : ℝ) (hM : 2 ≤ M₀)
    (C c θ : ℝ) (hC : 0 < C) (hc : 0 < c) (hθ : 0 ≤ θ) (p : ℝ) :
    (∀ N : ℕ, Summable (shellTailTerm d N (logCutoff N) (expEnvelope d C c θ)) ∧
      0 ≤ cutTheta d M₀ (expEnvelope d C c θ) N) ∧
    Tendsto (fun N : ℕ => (N : ℝ)^p * cutTheta d M₀ (expEnvelope d C c θ) N)
      atTop (𝓝 0) := by
  obtain ⟨K, hK, hb⟩ := expEnvelope_bound d C c θ hC hc
  exact cut_theta_decay d hd M₀ hM K c hK hc (expEnvelope d C c θ)
    (expEnvelope_nonneg d C c θ hC hc hθ) hb p

end StationaryStates.Common
