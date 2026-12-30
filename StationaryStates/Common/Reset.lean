import StationaryStates.Batch03

/-! The deterministic qubit reset has no unitary realization on the qubit. -/

noncomputable section
namespace StationaryStates.Common

open Matrix

/-- The two operators |0⟩⟨i| of the reset channel. -/
def resetOp (i : Fin 2) : Obs (Fin 2) := Matrix.single 0 i 1

/-- The output of the reset on every density matrix. -/
def resetProj : Obs (Fin 2) := Matrix.single 0 0 1

theorem reset_complete : ∑ i, (resetOp i)ᴴ * resetOp i = 1 := by
  simp only [resetOp, conjTranspose_single, star_one, single_mul_single_same,
    one_mul, sum_single_one]

theorem reset_action (R : Obs (Fin 2)) :
    ∑ i, resetOp i * R * (resetOp i)ᴴ = R.trace • resetProj := by
  simp only [resetOp, resetProj, conjTranspose_single, star_one, single_mul_mul_single,
    one_mul, mul_one, Matrix.trace, diag_apply, Finset.sum_smul, Matrix.smul_single, smul_eq_mul]

theorem reset_ne_mixed : resetProj ≠ (mixed (Fin 2)).mat := by
  intro h
  have he := congrArg (fun A : Obs (Fin 2) => A 1 1) h
  norm_num [resetProj, Matrix.single, mixed, Complex.real_smul] at he

/-- Unitary conjugation preserves the identity, while reset sends it to 2|0⟩⟨0|. -/
theorem reset_not_unitary (U : Obs (Fin 2)) (hU : U * Uᴴ = 1) :
    ¬ (∀ R : Obs (Fin 2), (∑ i, resetOp i * R * (resetOp i)ᴴ) = U * R * Uᴴ) := by
  intro h
  have hI := h 1
  rw [reset_action, Matrix.mul_one, hU] at hI
  have he := congrArg (fun A : Obs (Fin 2) => A 1 1) hI
  norm_num [resetProj, Matrix.single] at he

end StationaryStates.Common
