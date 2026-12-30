import StationaryStates.Common.GaussianGenerator

/-! A rank-one projection detects a nonzero action at each of two gaps. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

/-- The drift contributes zero at entry (0,0) for the projection onto basis vector 1. -/
theorem gapProbe_action_entry (E : Fin 2 → ℝ) :
    let A : Obs (Fin 2) := Matrix.single 1 1 1
    let V := fun s a => energyJump 1 1 s E (gapProbe a)
    energyGen 1 1 E gapProbe A 0 0 =
      ∫ s : ℝ, (‖V s () 1 0‖ : ℂ) ^ 2 ∂gaussianReal 0 1 := by
  intro A V
  rw [energyGen_apply, Fintype.sum_unique, Matrix.sub_apply, Matrix.sub_apply,
    obs_integral_entry (energyJump_obs_integrable 1 1 E (gapProbe ()) A)]
  norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.conj_mul', V]

theorem gapProbe_action_zero :
    let A : Obs (Fin 2) := Matrix.single 1 1 1
    energyGen 1 1 ![0, 0] gapProbe A 0 0 =
      1 := by
  refine (gapProbe_action_entry ![0, 0]).trans ?_
  simp_rw [fun s => (gapProbe_zero s).1]
  simp

theorem gapProbe_action_one :
    let A : Obs (Fin 2) := Matrix.single 1 1 1
    energyGen 1 1 ![0, 1] gapProbe A 0 0 =
      (Real.exp (-3 / 2) : ℂ) := by
  refine (gapProbe_action_entry ![0, 1]).trans ?_
  simp_rw [fun s => (gapProbe_one_jump s).1, norm_mul, Complex.norm_exp_I_mul_ofReal,
    one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [integral_const, probReal_univ, one_smul, pow_two, ← Complex.ofReal_mul, ← Real.exp_add]
  norm_num

end StationaryStates.Common
