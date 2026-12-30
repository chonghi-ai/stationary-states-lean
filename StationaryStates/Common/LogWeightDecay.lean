import StationaryStates.Common.LogCutoff
import StationaryStates.Common.LogSquareDecay

/-! The two scalar remainders at the common logarithmic cutoff. -/
open Filter Topology
namespace StationaryStates.Common

theorem log_cutoff_squeeze (c B p : ℝ) (q r : ℕ) (hc : 0 < c) (hB : 0 ≤ B)
    (F : ℕ → ℝ) (hF : ∀ᶠ N : ℕ in atTop, 0 ≤ F N ∧
      F N ≤ B * (1 + (N : ℝ))^r * Real.exp (-c * (logCutoff N : ℝ))) :
    Tendsto (fun N : ℕ => (N : ℝ)^p * (1 + (N : ℝ))^q * F N) atTop (𝓝 0) := by
  have hg := (log_square_poly_decay c p (q+r) hc).const_mul B
  rw [mul_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [hF, eventually_gt_atTop (0 : ℕ)] with N h hN
    exact mul_nonneg (by positivity) h.1
  · filter_upwards [hF, logCutoff_bounds, eventually_gt_atTop (0 : ℕ)] with N h hm hN
    have hexp : Real.exp (-c * (logCutoff N : ℝ)) ≤ Real.exp (-c * (Real.log (N : ℝ))^2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm.2.2.1 (neg_nonpos.mpr hc.le))
    calc
      _ ≤ (N : ℝ)^p * (1 + (N : ℝ))^q *
          (B * (1 + (N : ℝ))^r * Real.exp (-c * (Real.log (N : ℝ))^2)) :=
        mul_le_mul_of_nonneg_left
          (h.2.trans (mul_le_mul_of_nonneg_left hexp (by positivity))) (by positivity)
      _ = _ := by rw [pow_add]; ring

theorem log_weight_decay (d : ℕ) (hd : 1 ≤ d) (K c : ℝ) (hK : 0 < K) (hc : 0 < c)
    (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) (p : ℝ) (q : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ)^p * (1 + (N : ℝ))^q * e (logCutoff N)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (N : ℝ)^p * (1 + (N : ℝ))^q *
      shellD2 d N (logCutoff N) e) atTop (𝓝 0) := by
  constructor
  · refine log_cutoff_squeeze c K p q d hc hK.le (fun N => e (logCutoff N)) ?_
    filter_upwards [logCutoff_bounds] with N hm
    have hmn : (logCutoff N : ℝ) ≤ N := by exact_mod_cast hm.2.1
    refine ⟨he _, (hb _).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add_right hmn (1 : ℝ)) d) hK.le) (Real.exp_pos _).le
  · obtain ⟨H, hH, htail⟩ := uniform_tail_bound d hd K c hK hc
    refine log_cutoff_squeeze c (H * 4^(d-1)) p q ((d-1)+d) hc (by positivity)
      (fun N => shellD2 d N (logCutoff N) e) ?_
    filter_upwards [logCutoff_bounds] with N hm
    obtain ⟨_, h0, _, hub⟩ := htail N (logCutoff N) e he hb
    refine ⟨h0, (hub hm.2.1).trans ?_⟩
    have hr : 4 * (N : ℝ) + 3 ≤ 4 * (1 + (N : ℝ)) := by linarith
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc
      _ ≤ H * (4 * (1 + (N : ℝ)))^(d-1) * (1 + (N : ℝ))^d :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) hH.le)
          (by positivity)
      _ = _ := by rw [mul_pow, pow_add]; ring

end StationaryStates.Common
