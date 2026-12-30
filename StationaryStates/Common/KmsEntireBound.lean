import StationaryStates.Common.KmsEntireKernel

/-! Uniform bounds on a complex disk, with an integrable real Gaussian
envelope for both the translate and its complex derivative. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology MeasureTheory

def entireEnvelope (κ R t : ℝ) : ℝ :=
  (‖((κ * (Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)‖ * Real.exp (κ ^ 2 / 2 * R ^ 2)) *
    Real.exp (-(κ ^ 2 / 4) * t ^ 2)

theorem entireKernel_bound (κ t : ℝ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖entireKernel κ z t‖ ≤ entireEnvelope κ R t := by
  have hs : z.re * z.re + z.im * z.im ≤ R ^ 2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  rw [entireKernel, norm_mul, Complex.norm_exp, entireEnvelope, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  simp only [neg_mul, Complex.neg_re, sq, Complex.mul_re,
    Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
  have h0 : z.re*z.re + z.im*z.im - t^2/2 ≥
      -((t - z.re) * (t - z.re) - -z.im * -z.im) := by
    nlinarith [sq_nonneg (t - 2*z.re)]
  linarith only [mul_le_mul_of_nonneg_left h0 (sq_nonneg κ),
    mul_le_mul_of_nonneg_left hs (sq_nonneg κ)]

theorem entireKernel_deriv_bound (κ t : ℝ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(κ : ℂ) ^ 2 * ((t : ℂ) - z) * entireKernel κ z t‖ ≤
      κ ^ 2 * (|t| + R) * entireEnvelope κ R t := by
  have hd : ‖(t : ℂ) - z‖ ≤ |t| + R := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add_right hz _
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
    (entireKernel_bound κ t hz) (norm_nonneg _) (by have := (norm_nonneg _).trans hz; positivity)

theorem entireKernel_integrable {κ : ℝ} (hκ : 0 < κ) (z : ℂ) :
    Integrable (entireKernel κ z) volume := by
  have h : Integrable (entireEnvelope κ ‖z‖) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < κ ^ 2 / 4)).const_mul _
  refine h.mono' ?_ (Eventually.of_forall fun t => entireKernel_bound κ t le_rfl)
  exact (show Continuous (entireKernel κ z) by unfold entireKernel; fun_prop).aestronglyMeasurable

theorem entireEnvelope_deriv_integrable {κ : ℝ} (hκ : 0 < κ) (R : ℝ) :
    Integrable (fun t => κ ^ 2 * (|t| + R) * entireEnvelope κ R t) volume := by
  let C := ‖((κ * (Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)‖ * Real.exp (κ ^ 2 / 2 * R ^ 2)
  have hd : 0 < κ ^ 2 / 4 := by positivity
  have hi : Integrable (fun t : ℝ => κ ^ 2 * C *
      (‖t * Real.exp (-(κ ^ 2 / 4) * t ^ 2)‖ + R * Real.exp (-(κ ^ 2 / 4) * t ^ 2))) volume :=
    ((integrable_mul_exp_neg_mul_sq hd).norm.add
      ((integrable_exp_neg_mul_sq hd).const_mul R)).const_mul (κ ^ 2 * C)
  refine Integrable.congr hi (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [norm_mul, Real.norm_eq_abs t, Real.norm_eq_abs (Real.exp _),
    abs_of_pos (Real.exp_pos _)]
  unfold entireEnvelope C
  ring

end StationaryStates.Common
