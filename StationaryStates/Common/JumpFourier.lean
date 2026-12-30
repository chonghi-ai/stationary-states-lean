import StationaryStates.Common.JumpKernel

/-! Dilation and positive modulation of the actual Lebesgue Gaussian. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory

/-- The two positive phases add before rescaling the time variable. -/
theorem fKernel_shift (β κ : ℝ) (hκ : 0 < κ) (ν : ℝ) :
    kernelHat (fKernel β κ) ν =
      (Real.exp (κ ^ 2 * β ^ 2 / 32) : ℂ) * (wHat ((ν + κ ^ 2 * β / 4) / κ) : ℂ) := by
  let u := (ν + κ ^ 2 * β / 4) / κ
  let g : ℝ → ℂ := fun s => gaussianKernel s * Complex.exp (Complex.I * (s : ℂ) * (u : ℂ))
  have hg : (∫ s, g s) = (wHat u : ℂ) := gaussianKernel_fourier u
  have hu : κ * u = κ ^ 2 * β / 4 + ν := by
    rw [show u = (ν + κ ^ 2 * β / 4) / κ from rfl, mul_div_cancel₀ _ hκ.ne', add_comm]
  calc
    _ = (Real.exp (κ ^ 2 * β ^ 2 / 32) : ℂ) * (κ : ℂ) * ∫ t : ℝ, g (κ * t) := by
      rw [kernelHat, ← integral_const_mul]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun t => ?_
      dsimp only [fKernel, g]
      rw [mul_assoc, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← hu,
        mul_assoc, Complex.ofReal_mul, Complex.ofReal_mul]
      congr 3
      ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left, hg, abs_of_pos (inv_pos.mpr hκ), Complex.real_smul,
        Complex.ofReal_inv, ← mul_assoc, mul_assoc _ (κ : ℂ),
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hκ.ne'), mul_one]

/-- The Gaussian normalization cancels the constant term, leaving a negative linear tilt. -/
theorem fKernel_fourier (β κ : ℝ) (hκ : 0 < κ) (ν : ℝ) :
    kernelHat (fKernel β κ) ν = (fHat β κ ν : ℂ) := by
  rw [fKernel_shift β κ hκ ν, wHat, fHat, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  field_simp
  ring

end StationaryStates.Common
