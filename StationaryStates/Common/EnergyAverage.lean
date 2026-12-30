import StationaryStates.Common.JumpPhase
import StationaryStates.Common.MatrixIntegral
import StationaryStates.Common.StandardGaussian

/-! The Gaussian average of the finite family of jump squares, in the
energy basis of Batch 08. Both sides are actual complex matrices. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

variable {ι α : Type} [Fintype ι] [Fintype α]

/-- A single matrix-valued square has integrable entries and is Bochner integrable. -/
theorem energyJump_square_integrable (β κ : ℝ) (E : ι → ℝ) (A : Obs ι) :
    Integrable (fun s : ℝ => (energyJump β κ s E A)ᴴ * energyJump β κ s E A)
      (gaussianReal 0 1) := by
  apply obs_integrable
  intro i j
  rw [funext fun s => energyJump_square_entry β κ s E A i j]
  exact (standardGaussian_phase_integrable (E i - E j)).mul_const _

theorem energyJump_sum_integrable (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι) :
    Integrable (fun s : ℝ => ∑ a, (energyJump β κ s E (F a))ᴴ * energyJump β κ s E (F a))
      (gaussianReal 0 1) :=
  integrable_finset_sum _ fun a _ => energyJump_square_integrable β κ E (F a)

/-- Commuting the integral and finite sum uses integrability of each term. -/
theorem energyJump_integral_sum (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι) :
    (∫ s : ℝ, ∑ a, (energyJump β κ s E (F a))ᴴ * energyJump β κ s E (F a)
        ∂gaussianReal 0 1) =
      ∑ a, ∫ s : ℝ, (energyJump β κ s E (F a))ᴴ * energyJump β κ s E (F a)
        ∂gaussianReal 0 1 :=
  integral_finset_sum _ fun a _ => energyJump_square_integrable β κ E (F a)

/-- Evaluate the integral using the characteristic function at each energy gap. -/
theorem energyR_integral (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι) :
    energyR β κ E F =
      ∫ s : ℝ, ∑ a, (energyJump β κ s E (F a))ᴴ * energyJump β κ s E (F a)
        ∂gaussianReal 0 1 := by
  apply Matrix.ext
  intro i j
  rw [obs_integral_entry (energyJump_sum_integrable β κ E F)]
  simp_rw [energyJump_sum_entry]
  rw [integral_mul_const, standardGaussian_phase_integral]
  rfl

/-- A L369 and B L383, with the desired order of sum and integral. -/
theorem energyR_gaussian_average (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι) :
    energyR β κ E F =
      ∑ a, ∫ s : ℝ, (energyJump β κ s E (F a))ᴴ * energyJump β κ s E (F a)
        ∂gaussianReal 0 1 :=
  (energyR_integral β κ E F).trans (energyJump_integral_sum β κ E F)

/-- The drift matches the averaged jump squares; no pointwise drift equation. -/
theorem energyK_gaussian_average (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι) :
    energyK β κ E F + (energyK β κ E F)ᴴ =
      ∑ a, ∫ s : ℝ, (energyJump β κ s E (F a))ᴴ * energyJump β κ s E (F a)
        ∂gaussianReal 0 1 :=
  (energyK_add_adjoint β κ E F).trans (energyR_gaussian_average β κ E F)

end StationaryStates.Common
