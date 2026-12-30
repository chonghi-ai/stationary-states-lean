import StationaryStates.Common.JumpKernel

/-! The pointwise envelope and exact integral of the modulus of the jump kernel. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory ProbabilityTheory

/-- The modulation phase has unit modulus. -/
theorem fKernel_norm (β κ : ℝ) (hκ : 0 < κ) (t : ℝ) :
    ‖fKernel β κ t‖ = Real.exp (κ ^ 2 * β ^ 2 / 32) * κ * (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(κ ^ 2 * t ^ 2) / 2) := by
  rw [fKernel, norm_mul, mul_assoc Complex.I, ← Complex.ofReal_mul t,
    Complex.norm_exp_I_mul_ofReal, mul_one, norm_mul, norm_mul,
    Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_of_nonneg hκ.le,
    gaussianKernel, Complex.norm_of_nonneg (by positivity), mul_pow, ← mul_assoc]

/-- Scaling the normalized Gaussian cancels the prefactor κ. -/
theorem fKernel_integral_norm (β κ : ℝ) (hκ : 0 < κ) :
    (∫ t : ℝ, ‖fKernel β κ t‖) = Real.exp (κ ^ 2 * β ^ 2 / 32) := by
  have h (t : ℝ) : ‖fKernel β κ t‖ =
      Real.exp (κ ^ 2 * β ^ 2 / 32) * κ * gaussianPDFReal 0 1 (κ * t) := by
    rw [fKernel_norm β κ hκ]
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, mul_pow, mul_assoc]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_mul_left (gaussianPDFReal 0 1) κ,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero, abs_of_pos (inv_pos.mpr hκ), smul_eq_mul,
    mul_one, mul_assoc, mul_inv_cancel₀ hκ.ne', mul_one]

end StationaryStates.Common
