import StationaryStates.Batch30

/-! Superpolynomial scalar decay at the logarithmic scale in A L902 and B L1586. -/
open Filter Topology
namespace StationaryStates.Common

theorem log_square_decay (c p : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => (N : ℝ)^p * Real.exp (-c * (Real.log (N : ℝ))^2)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun N : ℕ => Real.exp (-Real.log (N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlog)
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hzero
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop ((p+1)/c))]
    with N hN hlarge
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : p + 1 ≤ Real.log (N : ℝ) * c := (div_le_iff₀ hc).mp hlarge
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le h1), ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h2 (Real.log_nonneg h1)]

theorem log_square_poly_decay (c p : ℝ) (q : ℕ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => (N : ℝ)^p * (1 + (N : ℝ))^q *
      Real.exp (-c * (Real.log (N : ℝ))^2)) atTop (𝓝 0) := by
  have hzero := (log_square_decay c (p + (q : ℝ)) hc).const_mul ((2 : ℝ)^q)
  rw [mul_zero] at hzero
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hzero
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hle : 1 + (N : ℝ) ≤ 2 * (N : ℝ) := by linarith
  calc
    _ ≤ (N : ℝ)^p * (2 * (N : ℝ))^q * Real.exp (-c * (Real.log (N : ℝ))^2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle q) (by positivity))
        (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, Real.rpow_add_natCast (zero_lt_one.trans_le h1).ne']
      ring

end StationaryStates.Common
