import StationaryStates.Batch33

/-! B lines 1584–1585 and 1597–1598. The time window does not depend on r. -/
open Filter
noncomputable section
namespace StationaryStates.Common

def cutConstant (d : ℕ) (M₀ : ℝ) : ℝ := 4 * Real.exp 2 * M₀ * 10^(d+1)

def cutWindow (d : ℕ) (M₀ : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) / (cutConstant d M₀ * (Real.log (N : ℝ))^(2*d+2))

theorem cut_geometry_bound (d : ℕ) : ∀ᶠ N : ℕ in atTop,
    4 * (logCutoff N : ℝ) * (4 * (logCutoff N : ℝ) + 1)^d ≤
      4 * (5 * (logCutoff N : ℝ))^(d+1) ∧
    4 * (5 * (logCutoff N : ℝ))^(d+1) ≤
      4 * 10^(d+1) * (Real.log (N : ℝ))^(2*d+2) := by
  filter_upwards [logCutoff_bounds] with N hm
  have hm1 : 1 ≤ (logCutoff N : ℝ) := by exact_mod_cast hm.1
  have hbase : 4 * (logCutoff N : ℝ) + 1 ≤ 5 * (logCutoff N : ℝ) := by linarith
  have htop : 5 * (logCutoff N : ℝ) ≤ 10 * (Real.log (N : ℝ))^2 := by
    linarith only [hm.2.2.2]
  constructor
  · calc
      _ ≤ 4 * (5 * (logCutoff N : ℝ)) * (5 * (logCutoff N : ℝ))^d :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hbase d)
          (by positivity) (by positivity)
      _ = _ := by rw [pow_succ' _ d, mul_assoc]
  · calc
      _ ≤ 4 * (10 * (Real.log (N : ℝ))^2)^(d+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htop _) (by norm_num)
      _ = _ := by
        rw [mul_pow, ← pow_mul, show 2 * (d+1) = 2*d+2 by omega, mul_assoc]

theorem cut_window_bounds (d : ℕ) (M₀ : ℝ) (hM : 2 ≤ M₀) : ∀ᶠ N : ℕ in atTop,
    1 ≤ cutConstant d M₀ * (Real.log (N : ℝ))^(2*d+2) ∧
    0 < cutWindow d M₀ N ∧ cutWindow d M₀ N ≤ (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop 1)] with N hN hl
  change 1 ≤ Real.log (N : ℝ) at hl
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  have he : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hc : 1 ≤ cutConstant d M₀ := by
    unfold cutConstant
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) he)
        (by linarith only [hM])) (one_le_pow₀ (by norm_num))
  have hden := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (n := 2*d+2) hl)
  exact ⟨hden, div_pos hn (zero_lt_one.trans_le hden), div_le_self hn.le hden⟩

end StationaryStates.Common
