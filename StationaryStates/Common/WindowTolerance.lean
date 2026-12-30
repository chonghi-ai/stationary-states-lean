import StationaryStates.Common.OuterWindow

/-! Two outer-box errors share one cutoff. The scalar multiplier may be zero. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

theorem outer_weight_decay (d : ℕ) (hd : 1 ≤ d) (M₀ : ℝ) (hM : 2 ≤ M₀)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) (p a : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)^p * (2 * cutTheta d M₀ e N * a)) atTop (𝓝 0) := by
  have h := (cut_theta_decay d hd M₀ hM K c hK hc e he hb p).2.const_mul (2 * a)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards with N
  ring

theorem outer_window_tolerance (d : ℕ) (hd : 1 ≤ d) (M₀ : ℝ) (hM : 2 ≤ M₀)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j))
    (a t₀ ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, t₀ ≤ cutWindow d M₀ N ∧ 2 * cutTheta d M₀ e N * a < ε := by
  have h := outer_weight_decay d hd M₀ hM K c hK hc e he hb 0 a
  filter_upwards [(cutWindow_tendsto d M₀ hM).eventually (eventually_ge_atTop t₀),
    h.eventually (gt_mem_nhds hε)] with N hw ht
  exact ⟨hw, by simpa only [Real.rpow_zero, one_mul] using ht⟩

end StationaryStates.Common
