import StationaryStates.Batch14
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Two integrable derivatives give an integrable Fourier transform on the line. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped FourierTransform Real

/-- Combine the uniform bounds for the transforms of g and g₂ to get a
single integrable majorant, including at frequency zero. -/
theorem transform_integrable_of_two_derivatives (g g₁ g₂ : ℝ → ℂ)
    (hg : Integrable g volume) (h₁ : Integrable g₁ volume) (h₂ : Integrable g₂ volume)
    (d : ∀ x, HasDerivAt g (g₁ x) x) (d₁ : ∀ x, HasDerivAt g₁ (g₂ x) x) :
    Integrable (𝓕 g) volume := by
  let M := fun f : ℝ → ℂ => ∫ y, ‖f y‖
  have bound (f : ℝ → ℂ) (x : ℝ) : ‖𝓕 f x‖ ≤ M f :=
    VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ ℝ) f x
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ) Real.continuous_fourierChar
      (continuous_fst.inner continuous_snd) hg
  have e : deriv g = g₁ := funext fun x => (d x).deriv
  have e₁ : deriv g₁ = g₂ := funext fun x => (d₁ x).deriv
  have a := Real.fourier_deriv hg (fun x => (d x).differentiableAt) (e.symm ▸ h₁)
  have b := Real.fourier_deriv h₁ (fun x => (d₁ x).differentiableAt) (e₁.symm ▸ h₂)
  rw [e] at a
  rw [e₁, a] at b
  let c := ‖(2 : ℂ) * (π : ℂ) * Complex.I‖ ^ 2
  have cp : 0 < c := by
    exact pow_pos (norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)) _
  refine (integrable_inv_one_add_sq.mul_const (M g + M g₂ / c)).mono'
    hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  apply (le_inv_mul_iff₀ (by positivity : 0 < 1 + x ^ 2)).mpr
  rw [add_mul, one_mul]
  refine add_le_add (bound g x) ((le_div_iff₀ cp).mpr ?_)
  refine le_trans (le_of_eq ?_) (bound g₂ x)
  rw [b]
  simp only [norm_smul, norm_mul _ (x : ℂ), Complex.norm_real, Real.norm_eq_abs, c]
  rw [← sq_abs x]
  ring

end StationaryStates.Common
