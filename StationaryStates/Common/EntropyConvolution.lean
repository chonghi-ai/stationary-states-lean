import StationaryStates.Common.EntropyFourier

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
theorem entropyQ_integrable (hβ : 0 < β) (hs : |s| < 1/2) :
    Integrable (entropyQ β s) volume := by
  have h := (entropyP_integrable hβ hs).integrable_convolution
    (ContinuousLinearMap.mul ℝ ℝ) gaussianKernel_integrable.re
  refine h.congr (Eventually.of_forall fun u => ?_)
  rw [convolution_mul,entropyQ]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)

theorem entropyQ_hat (hβ : 0 < β) (hs : |s| < 1/2) (ν : ℝ) :
    kernelHat (fun t => (entropyQ β s t:ℂ)) ν = (entropySymbol β s ν:ℂ) := by
  have hp := kernelPhase_integrable _ (entropyP_integrable hβ hs).ofReal ν
  have hw := kernelPhase_integrable _ gaussianKernel_integrable ν
  have hc := integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hp hw
  simp only [convolution_mul, ContinuousLinearMap.mul_apply'] at hc
  rw [gaussianKernel_fourier,← kernelHat] at hc
  erw [entropyP_hat hβ hs ν] at hc
  rw [kernelHat,entropySymbol, mul_comm (wHat _),Complex.ofReal_mul,← hc]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [entropyQ,← integral_complex_ofReal,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Complex.ofReal_mul, show ((gaussianKernel (u-t)).re:ℂ) = gaussianKernel (u-t) by
    rfl, mul_mul_mul_comm _ (Complex.exp _),← Complex.exp_add,
    Complex.ofReal_sub,show Complex.I * (t:ℂ)*ν + Complex.I * (u-t:ℂ)*ν = Complex.I*u*ν by ring,
    mul_comm (gaussianKernel _)]
  rfl

end StationaryStates.Common
