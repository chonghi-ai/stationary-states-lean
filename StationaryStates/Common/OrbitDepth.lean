import StationaryStates.Batch52

/-! The inner radius in the bulk estimate eventually contains every fixed
initial box. This strengthens the nonnegativity of that radius. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

theorem orbit_bulk_depth (d r : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ logCutoff n ∧ 1 ≤ bulkSteps d n ∧
      r + 2 * logCutoff n * bulkSteps d n ≤ n := by
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 2 + (2*d + 1))).bound
    (show (0 : ℝ) < 1/16 by norm_num)
  filter_upwards [logCutoff_bounds, bulkSteps_bounds d hd,
      tendsto_natCast_atTop_atTop.eventually hsmall, eventually_ge_atTop (2*r)] with n hm hk hn hr
  have hscale : (Real.log (n : ℝ))^(2 + (2*d + 1)) ≤ 1/16 * (n : ℝ) := by
    refine (le_abs_self _).trans ?_
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hn
  have hsize : 2 * (2 * (logCutoff n : ℝ) * (bulkSteps d n : ℝ)) ≤ (n : ℝ) := by
    calc
      _ ≤ 2 * (2 * (2 * (Real.log (n : ℝ))^2) * (2 * (Real.log (n : ℝ))^(2*d + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left hm.2.2.2 (by norm_num)) hk.2.2.2
          (Nat.cast_nonneg _) (by positivity)) (by norm_num)
      _ = 16 * (Real.log (n : ℝ))^(2 + (2*d + 1)) := by rw [pow_add _ 2 (2*d + 1)]; ring
      _ ≤ (n : ℝ) := by linarith only [hscale]
  have h : 2 * (2 * logCutoff n * bulkSteps d n) ≤ n := by exact_mod_cast hsize
  exact ⟨hk.1, hk.1.trans hk.2.1, by omega⟩

theorem orbit_delta_tendsto (d : ℕ) (hd : 1 ≤ d) (M t₀ : ℝ) (hM : 2 ≤ M) (ht : 1 ≤ t₀)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    Tendsto (bulkDelta d M t₀ e) atTop (𝓝 0) := by
  simpa only [Real.rpow_zero, one_mul] using
    (bulk_delta_decay d hd M t₀ hM ht K c hK hc e he hb 0).2

end StationaryStates.Common
