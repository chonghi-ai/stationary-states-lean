import StationaryStates.Common.KSymbolBounds
import StationaryStates.Common.TransformIntegrable
import StationaryStates.Common.AngularInversion

/-! The drift kernel is the inverse integral of the frequency multiplier from Batch 08. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped FourierTransform

def kKernel (β : ℝ) : ℝ → ℂ := angularInverse (kSymbol β)

theorem kKernel_integrand_integrable (β t : ℝ) :
    Integrable (fun ν : ℝ => (kHat β ν : ℂ) * Complex.exp (-(Complex.I * (ν : ℂ) * (t : ℂ))))
      volume :=
  angularInverse_phase_integrable _ (kSymbol_integrable β) t

theorem kSymbol_transform_integrable (β : ℝ) : Integrable (𝓕 (kSymbol β)) volume :=
  transform_integrable_of_two_derivatives _ _ _ (kSymbol_integrable β)
    (kFirst_integrable β) (kSecond_integrable β) (kSymbol_hasDerivAt β) (kFirst_hasDerivAt β)

theorem kKernel_integrable (β : ℝ) : Integrable (kKernel β) volume :=
  angularInverse_integrable _ (kSymbol_transform_integrable β)

/-- Continuity gives the identity at every frequency, including at a multiple eigenvalue. -/
theorem kKernel_fourier (β ν : ℝ) :
    kernelHat (kKernel β) ν = (kHat β ν : ℂ) :=
  kernelHat_angularInverse _ (kSymbol_integrable β) (kSymbol_transform_integrable β) ν
    (kSymbol_hasDerivAt β ν).continuousAt

theorem kKernel_mass (β : ℝ) : (∫ t : ℝ, kKernel β t) = (1 / 2 : ℂ) := by
  simpa [kernelHat, kHat, wHat, one_div, one_add_one_eq_two] using kKernel_fourier β 0

/-- The asymmetric symbol distinguishes the two possible signs in Fourier inversion. -/
theorem kKernel_positive_gap_lt (β ν : ℝ) (hβ : 0 < β) (hν : 0 < ν) :
    (kernelHat (kKernel β) ν).re < (kernelHat (kKernel β) (-ν)).re := by
  rw [kKernel_fourier, kKernel_fourier, Complex.ofReal_re, Complex.ofReal_re, kHat, kHat,
    wHat, wHat, neg_sq]
  apply div_lt_div_of_pos_left (Real.exp_pos _) (by positivity)
  apply add_lt_add_right
  apply Real.exp_lt_exp.mpr
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (neg_lt_self hν) hβ) (by norm_num)

end StationaryStates.Common
