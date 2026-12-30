import StationaryStates.Batch13

/-! The modulated Gaussian in the positive-sign Fourier convention. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory

def fKernel (β κ t : ℝ) : ℂ :=
  (Real.exp (κ ^ 2 * β ^ 2 / 32) : ℂ) * (κ : ℂ) * gaussianKernel (κ * t) *
    Complex.exp (Complex.I * (t : ℂ) * ((κ ^ 2 * β / 4 : ℝ) : ℂ))

theorem fKernel_integrable (β κ : ℝ) (hκ : 0 < κ) :
    Integrable (fKernel β κ) volume := by
  have hw := gaussianKernel_integrable.comp_mul_left' hκ.ne'
  exact kernelPhase_integrable _ (hw.const_mul
    ((Real.exp (κ ^ 2 * β ^ 2 / 32) : ℂ) * (κ : ℂ))) (κ ^ 2 * β / 4)

end StationaryStates.Common
