import StationaryStates.Common.GaussTilt

/-! Complete the square at both signs of b. This also controls the scaled jump kernel. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory ProbabilityTheory

theorem gaussian_signed_tilt (b t : ℝ) :
    ‖gaussianKernel t‖ * Real.exp (b * t) =
    Real.exp (b ^ 2 / 2) * gaussianPDFReal b 1 t := by
  rw [gaussianKernel, Complex.norm_of_nonneg (by positivity)]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add, ← mul_assoc, mul_comm (Real.exp _), mul_assoc,
    ← Real.exp_add]
  congr 2
  ring

theorem gaussian_abs_tilt_le (b t : ℝ) :
    ‖gaussianKernel t‖ * Real.exp (b * |t|) ≤
      Real.exp (b ^ 2 / 2) * (gaussianPDFReal b 1 t + gaussianPDFReal (-b) 1 t) := by
  rw [mul_add]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, gaussian_signed_tilt]
    exact le_add_of_nonneg_right
      (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))
  · rw [abs_of_nonpos ht, mul_neg, ← neg_mul, gaussian_signed_tilt, neg_sq]
    exact le_add_of_nonneg_left
      (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))

theorem gaussianKernel_hasTilt (b : ℝ) : HasTilt gaussianKernel b := by
  have hint := ((integrable_gaussianPDFReal b 1).add
    (integrable_gaussianPDFReal (-b) 1)).const_mul (Real.exp (b ^ 2 / 2))
  refine hint.mono' (gaussianKernel_integrable.norm.aestronglyMeasurable.mul
    (show Continuous (fun t : ℝ => Real.exp (b * |t|)) by fun_prop).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact gaussian_abs_tilt_le b t

theorem gaussianKernel_tiltedMass_le (b : ℝ) :
    tiltedMass gaussianKernel b ≤ 2 * Real.exp (b ^ 2 / 2) := by
  have hp := integrable_gaussianPDFReal b 1
  have hn := integrable_gaussianPDFReal (-b) 1
  refine (integral_mono (gaussianKernel_hasTilt b)
    ((hp.add hn).const_mul (Real.exp (b ^ 2 / 2))) (gaussian_abs_tilt_le b)).trans ?_
  rw [integral_const_mul, integral_add' hp hn, integral_gaussianPDFReal_eq_one b one_ne_zero,
    integral_gaussianPDFReal_eq_one (-b) one_ne_zero]
  exact le_of_eq (by ring)

/-- Dilation by κ changes the tilt parameter from b to b/κ. -/
theorem fKernel_tilt_scale (β κ : ℝ) (hκ : 0 < κ) (b t : ℝ) :
    ‖fKernel β κ t‖ * Real.exp (b * |t|) =
      Real.exp (κ ^ 2 * β ^ 2 / 32) * κ *
        (‖gaussianKernel (κ * t)‖ * Real.exp ((b / κ) * |κ * t|)) := by
  rw [fKernel_norm β κ hκ, gaussianKernel, Complex.norm_of_nonneg (by positivity),
    mul_pow, abs_mul, abs_of_pos hκ, ← mul_assoc (b / κ), div_mul_cancel₀ _ hκ.ne']
  ring

theorem fKernel_hasTilt (β κ : ℝ) (hκ : 0 < κ) (b : ℝ) :
    HasTilt (fKernel β κ) b := by
  unfold HasTilt
  simp_rw [fKernel_tilt_scale β κ hκ b]
  have hg := gaussianKernel_hasTilt (b / κ)
  unfold HasTilt at hg
  exact (hg.comp_mul_left' hκ.ne').const_mul _

theorem fKernel_tiltedMass_le (β κ : ℝ) (hκ : 0 < κ) (b : ℝ) :
    tiltedMass (fKernel β κ) b ≤
      kernelMass (fKernel β κ) * (2 * Real.exp ((b / κ) ^ 2 / 2)) := by
  rw [tiltedMass, kernelMass, fKernel_integral_norm β κ hκ]
  simp_rw [fKernel_tilt_scale β κ hκ b]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun s => ‖gaussianKernel s‖ * Real.exp ((b / κ) * |s|)) κ,
    abs_of_pos (inv_pos.mpr hκ), smul_eq_mul, ← mul_assoc, mul_assoc _ κ,
    mul_inv_cancel₀ hκ.ne', mul_one]
  exact mul_le_mul_of_nonneg_left (gaussianKernel_tiltedMass_le _) (Real.exp_pos _).le

end StationaryStates.Common
