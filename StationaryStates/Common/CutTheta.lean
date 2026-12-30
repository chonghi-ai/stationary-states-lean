import StationaryStates.Batch35

/-! B, line 1600. Neither the support radius nor the observation time enters this sequence. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

def cutTheta (d : ℕ) (M₀ : ℝ) (e : ℕ → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * (2 * (4 * (N : ℝ) + 1)^d * (e (logCutoff N) + M₀ * cutExp N) +
    shellD2 d N (logCutoff N) e)

theorem cut_theta_decay (d : ℕ) (hd : 1 ≤ d) (M₀ : ℝ) (hM : 2 ≤ M₀)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) (p : ℝ) :
    (∀ N : ℕ, Summable (shellTailTerm d N (logCutoff N) e) ∧ 0 ≤ cutTheta d M₀ e N) ∧
    Tendsto (fun N : ℕ => (N : ℝ)^p * cutTheta d M₀ e N) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M₀ := by linarith only [hM]
  obtain ⟨_, _, htail⟩ := uniform_tail_bound d hd K c hK hc
  have hall (N : ℕ) : Summable (shellTailTerm d N (logCutoff N) e) ∧
      0 ≤ cutTheta d M₀ e N := by
    obtain ⟨hsum, h0, _⟩ := htail N (logCutoff N) e he hb
    refine ⟨hsum, ?_⟩
    have hloc := he (logCutoff N)
    unfold cutTheta cutExp
    positivity
  refine ⟨hall, ?_⟩
  have hl := (log_weight_decay d hd K c hK hc e he hb p (d+1)).1.const_mul (2 * (4 : ℝ)^d * 1)
  have ht := (log_weight_decay d hd K c hK hc e he hb p 1).2
  have hx := cut_weighted_exp_decay d M₀ hM0 p
  have hs := (hl.add hx).add ht
  rw [mul_zero, add_zero, add_zero] at hs
  refine squeeze_zero' (Eventually.of_forall fun N => mul_nonneg (by positivity) (hall N).2) ?_ hs
  filter_upwards with N
  have hloc := (cut_prefactor_bounds d 1 zero_le_one N).2
  have hfar := (htail N (logCutoff N) e he hb).2.1
  have hN : (N : ℝ) ≤ (1 + (N : ℝ))^1 := by rw [pow_one]; linarith
  calc
    _ = (N : ℝ)^p * cutPrefactor d 1 N * e (logCutoff N) +
        (N : ℝ)^p * cutPrefactor d M₀ N * cutExp N +
        (N : ℝ)^p * (N : ℝ) * shellD2 d N (logCutoff N) e := by
      unfold cutTheta cutPrefactor
      ring
    _ ≤ (N : ℝ)^p * ((2 * (4 : ℝ)^d * 1) * (1 + (N : ℝ))^(d+1)) * e (logCutoff N) +
        (N : ℝ)^p * cutPrefactor d M₀ N * cutExp N +
        (N : ℝ)^p * (1 + (N : ℝ))^1 * shellD2 d N (logCutoff N) e := by
      have hlocal := he (logCutoff N)
      gcongr
    _ = _ := by ring

end StationaryStates.Common
