import StationaryStates.Common.KmsGaussian

/-! Complex translation of a real Gaussian. At iβ the kernel has precisely
the modulation and prefactor of fKernel (4β). -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology MeasureTheory

def entireKernel (κ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ((κ * (Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) *
    Complex.exp (-((κ ^ 2 / 2 : ℝ) : ℂ) * ((t : ℂ) - z) ^ 2)

theorem entireKernel_real (κ s t : ℝ) :
    entireKernel κ s t = fKernel 0 κ (t - s) := by
  simp only [entireKernel, fKernel, gaussianKernel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div, Real.exp_zero, Complex.ofReal_zero, Complex.ofReal_one, one_mul,
    Complex.exp_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_sub, mul_assoc]
  congr 3
  ring

theorem entireKernel_imaginary (κ β t : ℝ) :
    entireKernel κ ((β : ℂ) * Complex.I) t = fKernel (4*β) κ t := by
  have he : -((κ ^ 2 / 2 : ℝ) : ℂ) * ((t : ℂ) - (β : ℂ) * Complex.I) ^ 2 =
      ((κ ^ 2 * (4*β) ^ 2 / 32 : ℝ) : ℂ) + ((-((κ * t) ^ 2) / 2 : ℝ) : ℂ) +
      Complex.I * (t : ℂ) * ((κ ^ 2 * (4*β) / 4 : ℝ) : ℂ) := by
    push_cast
    rw [sub_sq, mul_pow, Complex.I_sq]
    ring
  rw [entireKernel, he, Complex.exp_add, Complex.exp_add, fKernel, gaussianKernel]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp]
  ring

theorem entireKernel_deriv (κ t : ℝ) (z : ℂ) :
    HasDerivAt (fun w => entireKernel κ w t)
      ((κ : ℂ) ^ 2 * ((t : ℂ) - z) * entireKernel κ z t) z := by
  have h := ((((hasDerivAt_id' z).const_sub (t : ℂ)).pow 2).const_mul
    (-((κ ^ 2 / 2 : ℝ) : ℂ))).cexp.const_mul ((κ * (Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ)
  convert h using 1
  simp only [entireKernel, Pi.pow_apply, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

end StationaryStates.Common
