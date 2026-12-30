import StationaryStates.Batch10

/-! Exact KMS quadratic forms on the first basis projection, using the
two actions on the complementary projection computed in Batch 10. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped MatrixOrder

theorem gapProbe_kms_entry (E : Fin 2 → ℝ) :
    let P : Obs (Fin 2) := Matrix.single 0 0 1
    let Q : Obs (Fin 2) := Matrix.single 1 1 1
    let L := energyGen 1 1 E gapProbe
    kmsForm (energyGibbs 1 E) P (L P) =
      -((Real.exp (-E 0) / gibbsZ 1 E : ℝ) : ℂ) * L Q 0 0 := by
  intro P Q L
  have hp : P = 1 - Q := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Q, Matrix.single_apply, Matrix.one_apply]
  have hl : L P = -L Q := by
    rw [hp, map_sub, show L 1 = 0 from energyGen_one 1 1 E gapProbe, zero_sub]
  have hr : (gibbsEntryRoot 1 E 0 : ℂ) * (gibbsEntryRoot 1 E 0 : ℂ) =
      ((Real.exp (-E 0) / gibbsZ 1 E : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, gibbsEntryRoot, div_mul_div_comm,
      Real.mul_self_sqrt (gibbsZ_pos 1 E).le, ← Real.exp_add, add_halves, neg_one_mul]
  rw [hl, kmsForm, energyGibbs_sqrt, ← hr]
  simp only [P, Matrix.conjTranspose_single, star_one, Matrix.trace_single_mul, one_smul,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
  ring

theorem gapProbe_kms_zero :
    let P : Obs (Fin 2) := Matrix.single 0 0 1
    kmsForm (energyGibbs 1 ![0, 0]) P (energyGen 1 1 ![0, 0] gapProbe P) = -1 / 2 := by
  refine (gapProbe_kms_entry ![0, 0]).trans ?_
  rw [gapProbe_action_zero]
  norm_num [gibbsZ, Fin.sum_univ_two]

theorem gapProbe_kms_one :
    let P : Obs (Fin 2) := Matrix.single 0 0 1
    let z := kmsForm (energyGibbs 1 ![0, 1]) P (energyGen 1 1 ![0, 1] gapProbe P)
    z = ((-Real.exp (-3 / 2) / (1 + Real.exp (-1)) : ℝ) : ℂ) ∧ z.re < 0 := by
  intro P z
  have he : z = ((-Real.exp (-3 / 2) / (1 + Real.exp (-1)) : ℝ) : ℂ) := by
    refine (gapProbe_kms_entry ![0, 1]).trans ?_
    rw [gapProbe_action_one]
    norm_num [gibbsZ, Fin.sum_univ_two]
    ring
  refine ⟨he, ?_⟩
  rw [he, Complex.ofReal_re]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) (add_pos one_pos (Real.exp_pos _))

end StationaryStates.Common
