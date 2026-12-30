import StationaryStates.Batch05

/-! A two-level reference state with unequal weights and a genuinely
non-self-adjoint drift. All coefficients and tests use exact arithmetic. -/

noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder

def exampleRef : Density (Fin 2) where
  mat := diagonal ![9 / 25, 16 / 25]
  positive := by
    apply PosDef.posSemidef
    apply PosDef.diagonal
    norm_num [Fin.forall_fin_two]
  normalized := by norm_num [trace_diagonal, Fin.sum_univ_two]

def exampleJump (_ : Unit) : Obs (Fin 2) := !![3, 3; 4, 3]

def exampleDrift : Obs (Fin 2) := !![25 / 2, 9; 12, 9]

theorem exampleRef_faithful : exampleRef.mat.PosDef := by
  apply PosDef.diagonal
  norm_num [Fin.forall_fin_two]

theorem exampleRef_sqrt :
    CFC.sqrt exampleRef.mat = diagonal ![3 / 5, 4 / 5] := by
  have hs : (diagonal ![3 / 5, 4 / 5] : Obs (Fin 2)).PosSemidef := by
    apply PosDef.posSemidef
    apply PosDef.diagonal
    norm_num [Fin.forall_fin_two]
  apply (CFC.sqrt_eq_iff _ _ exampleRef.positive.nonneg hs.nonneg).mpr
  rw [diagonal_mul_diagonal]
  change diagonal _ = diagonal _
  apply congrArg diagonal
  funext i
  fin_cases i <;> norm_num

theorem exampleJump_balance (i : Unit) :
    exampleJump i * CFC.sqrt exampleRef.mat =
      CFC.sqrt exampleRef.mat * (exampleJump i)ᴴ := by
  rw [exampleRef_sqrt]
  apply Matrix.ext
  intro a b
  rw [mul_diagonal, diagonal_mul, conjTranspose_apply]
  fin_cases a <;> fin_cases b <;> norm_num [exampleJump]

theorem exampleDrift_balance :
    exampleDrift * CFC.sqrt exampleRef.mat = CFC.sqrt exampleRef.mat * exampleDriftᴴ := by
  rw [exampleRef_sqrt]
  apply Matrix.ext
  intro a b
  rw [mul_diagonal, diagonal_mul, conjTranspose_apply]
  fin_cases a <;> fin_cases b <;> norm_num [exampleDrift]

theorem example_driftEq : DriftEq exampleJump exampleDrift := by
  unfold DriftEq
  rw [Fintype.sum_unique]
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;>
    norm_num [exampleDrift, exampleJump, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]

theorem exampleDrift_not_hermitian : exampleDrift ≠ exampleDriftᴴ := by
  intro h
  have he := congrArg (fun M : Obs (Fin 2) => M 0 1) h
  norm_num [exampleDrift] at he

theorem example_gen_nonzero :
    genMap exampleJump exampleDrift (Matrix.single 0 0 1) ≠ 0 := by
  intro h
  have he := congrArg (fun M : Obs (Fin 2) => M 1 1) h
  norm_num [genMap_apply, krausMap_apply, exampleDrift, exampleJump,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] at he

end StationaryStates.Common
