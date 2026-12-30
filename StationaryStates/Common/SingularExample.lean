import StationaryStates.Batch05

/-! Reset to the pure zero state. Its KMS form has a nontrivial null direction. -/

noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped ComplexOrder MatrixOrder

/-- A normalized rank-one projector, used with the two reset operators. -/
def singularRef : Density (Fin 2) where
  mat := resetProj
  positive := by
    simpa only [resetProj, conjTranspose_single, star_one, single_mul_single_same,
      one_mul] using posSemidef_conjTranspose_mul_self resetProj
  normalized := by rw [resetProj, trace_single_eq_same]

theorem singularRef_det : singularRef.mat.det = 0 := by
  norm_num [singularRef, resetProj, det_fin_two, Matrix.single]

theorem singularRef_sqrt : CFC.sqrt singularRef.mat = resetProj := by
  apply CFC.sqrt_unique _ singularRef.positive.nonneg
  simp [singularRef, resetProj]

theorem singularRef_jump (i : Fin 2) :
    resetOp i * CFC.sqrt singularRef.mat = CFC.sqrt singularRef.mat * (resetOp i)ᴴ := by
  rw [singularRef_sqrt]
  by_cases hi : i = 0
  · simp [hi, resetOp, resetProj]
  · simp [resetOp, resetProj, hi, Ne.symm hi]

theorem singularRef_drift :
    halfId (Fin 2) * CFC.sqrt singularRef.mat =
      CFC.sqrt singularRef.mat * (halfId (Fin 2))ᴴ := by
  rw [halfId_star, halfId, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]

/-- The population projector on the other level is nonzero but has zero KMS square. -/
theorem singularRef_null :
    let A : Obs (Fin 2) := Matrix.single 1 1 1
    A ≠ 0 ∧ kmsForm singularRef A A = 0 := by
  intro A
  constructor
  · intro h
    have he := congrArg Matrix.trace h
    simp [A] at he
  · simp [kmsForm, singularRef_sqrt, A, resetProj]

end StationaryStates.Common
