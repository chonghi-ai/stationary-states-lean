import StationaryStates.Batch09

/-! Arbitrary insertions in both jump terms. Each summand in the
entrywise expansion has constant norm, even at repeated energies. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι]

/-- Integrability of the observable jump with an arbitrary matrix input. -/
theorem energyJump_obs_integrable (β κ : ℝ) (E : ι → ℝ) (B A : Obs ι) :
    Integrable (fun s : ℝ => (energyJump β κ s E B)ᴴ * A * energyJump β κ s E B)
      (gaussianReal 0 1) := by
  apply obs_integrable
  intro i j
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]
  refine integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => ?_
  refine (integrable_const (‖energyJump β κ 0 E B l i‖ * ‖A l k‖ *
    ‖energyJump β κ 0 E B k j‖)).mono' ?_ (Filter.Eventually.of_forall ?_)
  · simp only [energyJump, energyFilter, Matrix.of_apply, jumpMultiplier]
    fun_prop
  · intro s
    simp only [norm_star, norm_mul, energyJump, energyFilter, Matrix.of_apply, jumpMultiplier,
      mul_assoc Complex.I, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal, le_refl]

/-- Integrability of the predual jump without any positivity condition on its input. -/
theorem energyJump_pre_integrable (β κ : ℝ) (E : ι → ℝ) (B A : Obs ι) :
    Integrable (fun s : ℝ => energyJump β κ s E B * A * (energyJump β κ s E B)ᴴ)
      (gaussianReal 0 1) := by
  apply obs_integrable
  intro i j
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]
  refine integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => ?_
  refine (integrable_const (‖energyJump β κ 0 E B i l‖ * ‖A l k‖ *
    ‖energyJump β κ 0 E B j k‖)).mono' ?_ (Filter.Eventually.of_forall ?_)
  · simp only [energyJump, energyFilter, Matrix.of_apply, jumpMultiplier]
    fun_prop
  · intro s
    simp only [norm_star, norm_mul, energyJump, energyFilter, Matrix.of_apply, jumpMultiplier,
      mul_assoc Complex.I, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal, le_refl]

end StationaryStates.Common
