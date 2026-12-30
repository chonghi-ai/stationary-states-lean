import StationaryStates.Common.LogSteps

/-! The geometric factor divided by the step count, A lines 941–942. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

theorem bulk_ratio_bound (d : ℕ) (hd : 1 ≤ d) : ∀ᶠ n : ℕ in atTop,
    0 < (bulkSteps d n : ℝ) ∧ 0 < Real.log (n : ℝ) ∧
    0 ≤ (4 * (logCutoff n : ℝ) + 1)^d / (bulkSteps d n : ℝ) ∧
    (4 * (logCutoff n : ℝ) + 1)^d / (bulkSteps d n : ℝ) ≤
      (9 : ℝ)^d / Real.log (n : ℝ) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [bulkSteps_bounds d hd, logCutoff_bounds,
      hlog.eventually (eventually_ge_atTop 1)] with n hk hm hn
  change 1 ≤ Real.log (n : ℝ) at hn
  have hpos := zero_lt_one.trans_le hn
  have hk1 : 1 ≤ bulkSteps d n := hk.1.trans hk.2.1
  have hk0 : 0 < (bulkSteps d n : ℝ) := by exact_mod_cast (show 0 < bulkSteps d n from hk1)
  refine ⟨hk0, hpos, by positivity, (div_le_div_iff₀ hk0 hpos).mpr ?_⟩
  have hbase : 4 * (logCutoff n : ℝ) + 1 ≤ 9 * (Real.log (n : ℝ))^2 := by
    linarith [hm.2.2.2, one_le_pow₀ (n := 2) hn]
  calc
    _ ≤ (9 * (Real.log (n : ℝ))^2)^d * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase d) hpos.le
    _ = 9^d * (Real.log (n : ℝ))^(2*d+1) := by
      rw [mul_pow, pow_succ _ (2*d), pow_mul _ 2 d, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hk.2.2.1 (by positivity)

theorem bulk_ratio_tendsto (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => (4 * (logCutoff n : ℝ) + 1)^d / (bulkSteps d n : ℝ))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := bulk_ratio_bound d hd
  exact squeeze_zero' (h.mono fun _ hn => hn.2.2.1) (h.mono fun _ hn => hn.2.2.2)
    (tendsto_const_nhds.div_atTop hlog)

theorem bulk_threshold (d : ℕ) (hd : 1 ≤ d) (M₀ t₀ : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp 2 * (4 * (logCutoff n : ℝ) + 1)^d * M₀ * t₀ ≤ (bulkSteps d n : ℝ) := by
  have h := (bulk_ratio_tendsto d hd).const_mul (Real.exp 2 * M₀ * t₀)
  rw [mul_zero] at h
  filter_upwards [bulk_ratio_bound d hd, h.eventually (gt_mem_nhds zero_lt_one)] with n hn hlt
  change Real.exp 2 * M₀ * t₀ * (_ / (bulkSteps d n : ℝ)) < 1 at hlt
  rw [← mul_div_assoc, div_lt_iff₀ hn.1, one_mul] at hlt
  exact le_trans (by apply le_of_eq; ring) hlt.le

end StationaryStates.Common
