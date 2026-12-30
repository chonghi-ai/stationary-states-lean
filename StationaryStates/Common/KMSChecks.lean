import StationaryStates.Batch06

/-! Exact checks with the faithful, non-self-adjoint example of Batch 06.
The two quadratic forms differ already on one matrix unit. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped ComplexOrder MatrixOrder

theorem exampleRef_kms_decay :
    let A : Obs (Fin 2) := Matrix.single 0 0 1
    kmsForm exampleRef A (genMap exampleJump exampleDrift A) = -144 / 25 := by
  intro A
  rw [kmsForm, exampleRef_sqrt, show A = Matrix.single 0 0 1 from rfl,
    conjTranspose_single, trace_single_mul, mul_diagonal, diagonal_mul]
  norm_num [genMap_apply, krausMap_apply, exampleDrift, exampleJump,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, map_ofNat]

theorem exampleRef_kms_unit :
    kmsForm exampleRef 1 (genMap exampleJump exampleDrift 1) = 0 := by
  rw [genMap_one example_driftEq, kmsForm_one_left, Matrix.mul_zero, trace_zero]

theorem exampleRef_pairings_differ :
    let A : Obs (Fin 2) := Matrix.single 0 1 1
    let B := genMap exampleJump exampleDrift A
    kmsForm exampleRef A B = -6 ∧ (exampleRef.mat * (Aᴴ * B)).trace = -8 ∧
      kmsForm exampleRef A B ≠ (exampleRef.mat * (Aᴴ * B)).trace := by
  intro A B
  have he : B 0 1 = -25 / 2 := by
    norm_num [A, B, genMap_apply, krausMap_apply, exampleDrift, exampleJump,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.single, map_ofNat]
  rw [kmsForm, exampleRef_sqrt, show A = Matrix.single 0 1 1 from rfl,
    conjTranspose_single, trace_single_mul, mul_diagonal, diagonal_mul,
    Matrix.trace_mul_comm exampleRef.mat, Matrix.mul_assoc, trace_single_mul]
  norm_num [exampleRef, mul_diagonal, he]

theorem singularRef_not_faithful : ¬ singularRef.mat.PosDef := by
  intro h
  exact h.det_pos.ne' singularRef_det

end StationaryStates.Common
