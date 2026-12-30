import StationaryStates.Common.LogSteps

/-! The eventual depth constraint for the inner box in A L888–892. -/
open Filter
namespace StationaryStates.Common

theorem bulk_depth_eventually (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, 2 * logCutoff n * bulkSteps d n ≤ n ∧
      n - 2 * logCutoff n * bulkSteps d n + 2 * logCutoff n * bulkSteps d n = n := by
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 2 + (2*d + 1))).bound
    (show (0 : ℝ) < 1/8 by norm_num)
  filter_upwards [logCutoff_bounds, bulkSteps_bounds d hd,
      tendsto_natCast_atTop_atTop.eventually hsmall] with n hm hk hn
  have hscale : (Real.log (n : ℝ))^(2 + (2*d + 1)) ≤ 1/8 * (n : ℝ) := by
    refine (le_abs_self _).trans ?_
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using hn
  have hsize : 2 * (logCutoff n : ℝ) * (bulkSteps d n : ℝ) ≤ (n : ℝ) := by
    calc
      _ ≤ 2 * (2 * (Real.log (n : ℝ))^2) * (2 * (Real.log (n : ℝ))^(2*d + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm.2.2.2 (by norm_num)) hk.2.2.2
          (Nat.cast_nonneg _) (by positivity)
      _ = 8 * (Real.log (n : ℝ))^(2 + (2*d + 1)) := by rw [pow_add _ 2 (2*d + 1)]; ring
      _ ≤ (n : ℝ) := by linarith only [hscale]
  have h : 2 * logCutoff n * bulkSteps d n ≤ n := by exact_mod_cast hsize
  exact ⟨h, full_depth_size n (logCutoff n) (bulkSteps d n) h⟩

end StationaryStates.Common
