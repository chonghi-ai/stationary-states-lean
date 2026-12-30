import StationaryStates.Common.DuhamelPath

/-! A product formula at zero in a possibly noncommutative Banach algebra.
Only the tangent is matched. The two factors in the power estimate need not commute. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Topology

variable {E : Type*} [NormedRing E]

theorem gk_power_error [NormOneClass E] (x y : E) {B : ℝ} (hB : 1 ≤ B)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * B ^ n * ‖x - y‖ := by
  have hB0 := zero_le_one.trans hB
  induction n with
  | zero => simp
  | succ n ih =>
    have hyp := (norm_pow_le y n).trans (pow_le_pow_left₀ (norm_nonneg _) hy n)
    calc
      _ = ‖(x ^ n - y ^ n) * x + y ^ n * (x - y)‖ := by
        rw [pow_succ, pow_succ, sub_mul, mul_sub, sub_add_sub_cancel]
      _ ≤ ‖(x ^ n - y ^ n) * x‖ + ‖y ^ n * (x - y)‖ := norm_add_le _ _
      _ ≤ (n * B ^ n * ‖x - y‖) * B + B ^ n * ‖x - y‖ :=
        add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul ih hx (norm_nonneg _) ((norm_nonneg _).trans ih)))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hyp (norm_nonneg _)))
      _ ≤ (n * B ^ n * ‖x - y‖) * B + B ^ n * ‖x - y‖ * B :=
        add_le_add le_rfl (le_mul_of_one_le_right
          (mul_nonneg (pow_nonneg hB0 _) (norm_nonneg _)) hB)
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

variable [NormedAlgebra ℝ E] {f : ℝ → E} {A : E}

theorem gk_scaled_step (h0 : f 0 = 1) (h : HasDerivAt f A 0) :
    Tendsto (fun n : ℕ => (n : ℝ) • (f (n : ℝ)⁻¹ - 1)) atTop (𝓝 A) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, inv_inv, zero_add, h0] using
    h.tendsto_slope_zero_right.comp ht

theorem gk_step_bound [NormOneClass E] (h0 : f 0 = 1) (h : HasDerivAt f A 0) :
    ∀ᶠ n : ℕ in atTop, ‖f (n : ℝ)⁻¹‖ ≤ Real.exp ((‖A‖ + 1) / n) := by
  filter_upwards [(gk_scaled_step h0 h).norm.eventually (gt_mem_nhds (lt_add_one ‖A‖)),
    eventually_gt_atTop 0] with n hn hpos
  have hp : 0 < (n : ℝ) := by exact_mod_cast hpos
  have he : ‖f (n : ℝ)⁻¹ - 1‖ ≤ (‖A‖ + 1) / n := by
    rw [le_div_iff₀ hp, mul_comm]
    simpa only [norm_smul, Real.norm_natCast] using hn.le
  exact (norm_le_norm_sub_add _ (1 : E)).trans
    ((add_le_add he (norm_one (α := E)).le).trans (Real.add_one_le_exp _))

/-- A real step with value one and derivative A at zero has exponential product limit.
The scaled local error tends to zero and both sets of partial products stay bounded. -/
theorem gk_tangent_product [NormOneClass E] [CompleteSpace E]
    (h0 : f 0 = 1) (h : HasDerivAt f A 0) :
    Tendsto (fun n : ℕ => f (n : ℝ)⁻¹ ^ n) atTop (𝓝 (NormedSpace.exp A)) := by
  let g := fun s : ℝ => NormedSpace.exp (s • A)
  have hg0 : g 0 = 1 := by simp only [g, zero_smul, NormedSpace.exp_zero]
  have hg : HasDerivAt g A 0 := by
    simpa only [g, zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const A (0 : ℝ)
  have hdiff : Tendsto (fun n : ℕ =>
      Real.exp (‖A‖ + 1) * ‖(n : ℝ) • (f (n : ℝ)⁻¹ - g (n : ℝ)⁻¹)‖) atTop (𝓝 0) := by
    simpa only [← smul_sub, sub_sub_sub_cancel_right, sub_self, norm_zero, mul_zero] using
      (((gk_scaled_step h0 h).sub (gk_scaled_step hg0 hg)).norm.const_mul (Real.exp (‖A‖ + 1)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hdiff
  filter_upwards [gk_step_bound h0 h, gk_step_bound hg0 hg, eventually_gt_atTop 0]
    with n hf he hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpow : g (n : ℝ)⁻¹ ^ n = NormedSpace.exp A := by
    let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
    dsimp only [g]
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hB : 1 ≤ Real.exp ((‖A‖ + 1) / n) := Real.one_le_exp (by positivity)
  have hest := gk_power_error _ _ hB hf he n
  rw [hpow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hp.ne'] at hest
  rw [norm_smul, Real.norm_natCast, ← mul_assoc, mul_comm (Real.exp _)]
  exact hest

theorem gk_quadratic_product [NormOneClass E] [CompleteSpace E] (L R : E) (t : ℝ) :
    Tendsto (fun n : ℕ =>
      (1 + ((n : ℝ)⁻¹ * t) • L + ((n : ℝ)⁻¹ * t * ((n : ℝ)⁻¹ * t)) • R) ^ n)
      atTop (𝓝 (NormedSpace.exp (t • L))) := by
  refine gk_tangent_product (f := fun s => 1 + (s * t) • L + (s * t * (s * t)) • R)
    (by simp) ?_
  have hst := (hasDerivAt_id' (0 : ℝ)).mul_const t
  simpa only [zero_mul, mul_zero, add_zero, zero_add, zero_smul, one_mul] using
    (((hasDerivAt_const (0 : ℝ) (1 : E)).add
      (hst.smul_const L)).add ((hst.mul hst).smul_const R))

end StationaryStates.Common
