import StationaryStates.Batch14
import Mathlib.Analysis.Fourier.Inversion

/-! Angular frequencies: negative phase for the inverse, positive phase for kernelHat.
The normalization is derived from the real Fourier transform in mathlib. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped FourierTransform

def angularInverse (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ ν : ℝ, g ν * Complex.exp (-(Complex.I * (ν : ℂ) * (t : ℂ)))

theorem angularInverse_phase_integrable (g : ℝ → ℂ) (hg : Integrable g volume) (t : ℝ) :
    Integrable (fun ν : ℝ => g ν * Complex.exp (-(Complex.I * (ν : ℂ) * (t : ℂ)))) volume := by
  simpa only [Complex.ofReal_neg, mul_neg] using kernelPhase_integrable g hg (-t)

/-- 𝓕 uses cycles per unit time, so its argument is t/(2π). -/
theorem angularInverse_scale (g : ℝ → ℂ) (t : ℝ) :
    angularInverse g t = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * 𝓕 g ((2 * Real.pi)⁻¹ * t) := by
  rw [angularInverse, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ν => ?_
  dsimp only
  rw [smul_eq_mul, mul_comm (g ν)]
  have he : -2 * Real.pi * ν * ((2 * Real.pi)⁻¹ * t) = -(ν * t) := by
    field_simp
  rw [he, Complex.ofReal_neg, Complex.ofReal_mul]
  congr 2
  ring

theorem angularInverse_integrable (g : ℝ → ℂ) (hfg : Integrable (𝓕 g) volume) :
    Integrable (angularInverse g) volume := by
  rw [show angularInverse g = _ from funext (angularInverse_scale g)]
  exact (hfg.comp_mul_left' (show (2 * Real.pi)⁻¹ ≠ 0 by positivity)).const_mul _

/-- Under the two integrability conditions, inversion holds at every continuity point. -/
theorem kernelHat_angularInverse (g : ℝ → ℂ) (hg : Integrable g volume)
    (hfg : Integrable (𝓕 g) volume) (ν : ℝ) (hc : ContinuousAt g ν) :
    kernelHat (angularInverse g) ν = g ν := by
  let F : ℝ → ℂ := fun x => 𝓕 g x * Complex.exp (((2 * Real.pi * x * ν : ℝ) : ℂ) * Complex.I)
  have hF : (∫ x, F x) = g ν := by
    rw [← hg.fourierInv_fourier_eq hfg hc, Real.fourierInv_eq_fourier_neg,
      Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only [F]
    rw [smul_eq_mul, mul_comm (𝓕 g x), show -2 * Real.pi * x * -ν = 2 * Real.pi * x * ν by ring]
  calc
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F ((2 * Real.pi)⁻¹ * t) := by
      rw [kernelHat, ← integral_const_mul]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun t => ?_
      dsimp only [F]
      rw [angularInverse_scale, mul_assoc, mul_inv_cancel_left₀ (show 2 * Real.pi ≠ 0 by positivity),
        Complex.ofReal_mul t ν]
      congr 3
      ring
    _ = _ := by
      rw [Measure.integral_comp_inv_mul_left F, hF, abs_of_pos (show 0 < 2 * Real.pi by positivity),
        Complex.real_smul, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity))]

end StationaryStates.Common
