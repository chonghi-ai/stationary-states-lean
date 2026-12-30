import StationaryStates.Batch12

/-! The standard Gaussian as a complex-valued kernel for Lebesgue integration. -/
noncomputable section
namespace StationaryStates.Common

open ProbabilityTheory MeasureTheory

/-- The density of the standard Gaussian in the two manuscripts. -/
def gaussianKernel (s : ℝ) : ℂ :=
  (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s ^ 2) / 2) : ℝ) : ℂ)

theorem gaussianKernel_integrable : Integrable gaussianKernel volume := by
  unfold gaussianKernel
  simpa only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero] using
    (integrable_gaussianPDFReal 0 1).ofReal

/-- Rewrite the characteristic function from Batch 09 using the Lebesgue density. -/
theorem gaussianKernel_fourier (ν : ℝ) :
    (∫ s : ℝ, gaussianKernel s * Complex.exp (Complex.I * (s : ℂ) * (ν : ℂ))) =
      (wHat ν : ℂ) := by
  have h := standardGaussian_phase_integral ν
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  simpa only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, Complex.real_smul,
    gaussianKernel, wHat] using h

end StationaryStates.Common
