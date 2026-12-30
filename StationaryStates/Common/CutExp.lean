import StationaryStates.Batch34

/-! Scalar comparison for the last exponential in B, line 1600. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

def cutExp (N : ℕ) : ℝ := Real.exp (-((N : ℝ) / (8 * (Real.log (N : ℝ))^2)))

theorem cut_exp_scale : ∀ᶠ N : ℕ in atTop,
    1 ≤ Real.log (N : ℝ) ∧ 8 * (Real.log (N : ℝ))^4 ≤ (N : ℝ) ∧
    0 < 8 * (Real.log (N : ℝ))^2 ∧
    (Real.log (N : ℝ))^2 ≤ (N : ℝ) / (8 * (Real.log (N : ℝ))^2) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 4)).bound
    (show (0 : ℝ) < 1/8 by norm_num)
  filter_upwards [hlog.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually hsmall] with N hl hs
  change 1 ≤ Real.log (N : ℝ) at hl
  have hl0 := zero_lt_one.trans_le hl
  have hden : 0 < 8 * (Real.log (N : ℝ))^2 := by positivity
  have h4 : (Real.log (N : ℝ))^4 ≤ 1/8 * (N : ℝ) := by
    refine (le_abs_self _).trans ?_
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using hs
  have h8 : 8 * (Real.log (N : ℝ))^4 ≤ (N : ℝ) := by linarith only [h4]
  refine ⟨hl, h8, hden, (le_div_iff₀ hden).mpr ?_⟩
  calc
    _ = 8 * (Real.log (N : ℝ))^4 := by ring
    _ ≤ _ := h8

theorem cut_exp_bound : ∀ᶠ N : ℕ in atTop,
    0 < cutExp N ∧ cutExp N ≤ Real.exp (-(Real.log (N : ℝ))^2) := by
  filter_upwards [cut_exp_scale] with N hs
  exact ⟨Real.exp_pos _, Real.exp_le_exp.mpr (neg_le_neg hs.2.2.2)⟩

theorem cut_exp_poly_decay (p : ℝ) (q : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ)^p * (1 + (N : ℝ))^q * cutExp N) atTop (𝓝 0) := by
  have h := log_square_poly_decay 1 p q zero_lt_one
  simp only [neg_one_mul] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [cut_exp_bound] with N hn
    exact mul_nonneg (by positivity) hn.1.le
  · filter_upwards [cut_exp_bound] with N hn
    exact mul_le_mul_of_nonneg_left hn.2 (by positivity)

end StationaryStates.Common
