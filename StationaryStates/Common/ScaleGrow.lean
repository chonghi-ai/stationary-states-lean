import StationaryStates.Batch52

/-! B L1647–1652. An exponentially growing box satisfies the logarithmic
window constraint at every sufficiently large real time. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

def cutScaleChoice (δ t : ℝ) : ℕ := ⌈Real.exp (δ * t)⌉₊

theorem cutScaleChoice_tendsto {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (cutScaleChoice δ) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hδ))

theorem cutLog_le_window (d : ℕ) (M : ℝ) (hM : 2 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ δ * cutWindow d M N := by
  have hM0 : 0 < M := by linarith
  have hc : 0 < cutConstant d M := by unfold cutConstant; positivity
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 2*d+2+1)).bound
    (show 0 < δ / cutConstant d M by positivity)
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually hsmall]
    with N hn hs
  have hlog : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hscale : Real.log (N : ℝ) ^ (2*d+2+1) ≤ δ / cutConstant d M * N := by
    refine (le_abs_self _).trans ?_
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using hs
  rw [cutWindow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = cutConstant d M * Real.log (N : ℝ) ^ (2*d+2+1) := by rw [pow_succ]; ring
    _ ≤ cutConstant d M * (δ / cutConstant d M * N) := mul_le_mul_of_nonneg_left hscale hc.le
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']

theorem cutScaleChoice_window (d : ℕ) (M : ℝ) (hM : 2 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, t ≤ cutWindow d M (cutScaleChoice δ t) := by
  filter_upwards [(cutScaleChoice_tendsto hδ).eventually (cutLog_le_window d M hM hδ)] with t ht
  have he : Real.exp (δ * t) ≤ (cutScaleChoice δ t : ℝ) := Nat.le_ceil _
  exact (mul_le_mul_iff_right₀ hδ).mp
    (((Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le he)).mpr he).trans ht)

theorem cutScaleChoice_card (d : ℕ) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    {b : ℝ} (hb : 0 < b) :
    ((latticeBox d (cutScaleChoice δ t)).card : ℝ)^b ≤
      5 ^ ((d : ℝ) * b) * Real.exp (δ * t * ((d : ℝ) * b)) := by
  have h5 : 2 * (cutScaleChoice δ t : ℝ) + 1 ≤ 5 * Real.exp (δ * t) := by
    unfold cutScaleChoice
    linarith only [Nat.ceil_lt_add_one (Real.exp_pos (δ * t)).le,
      Real.one_le_exp (mul_nonneg hδ.le ht)]
  rw [latticeBox, card_latticeBall, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, ← Real.rpow_natCast_mul (by positivity), Real.exp_mul,
    ← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) h5 (by positivity)

end StationaryStates.Common
