import StationaryStates.Batch08
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The probability law and the positive-sign Fourier convention in A and B. -/
noncomputable section
namespace StationaryStates.Common

open ProbabilityTheory MeasureTheory

/-- The standard Gaussian used below has the required Lebesgue density. -/
theorem standardGaussian_density :
    gaussianReal 0 1 = volume.withDensity
      (fun s : ℝ => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s ^ 2) / 2))) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  simp only [gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]

/-- The phase has norm one, so it is integrable even at zero frequency. -/
theorem standardGaussian_phase_integrable (ν : ℝ) :
    Integrable (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ) * (ν : ℂ))) (gaussianReal 0 1) := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall ?_)
  intro s
  rw [mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]

/-- Characteristic function of the actual probability measure, in the
phase order used for the matrix entries. -/
theorem standardGaussian_phase_integral (ν : ℝ) :
    (∫ s : ℝ, Complex.exp (Complex.I * (s : ℂ) * (ν : ℂ)) ∂gaussianReal 0 1) =
      (Real.exp (-(ν ^ 2) / 2) : ℂ) := by
  calc
    _ = charFun (gaussianReal 0 1) ν := by
      rw [charFun_apply_real]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun s => ?_
      change Complex.exp (Complex.I * (s : ℂ) * (ν : ℂ)) =
        Complex.exp ((ν : ℂ) * (s : ℂ) * Complex.I)
      congr 1
      ring
    _ = _ := by
      rw [charFun_gaussianReal, Complex.ofReal_exp]
      simp [Complex.ofReal_div, Complex.ofReal_pow, neg_div]

end StationaryStates.Common
