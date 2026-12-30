import StationaryStates.Common.Generator

/-! An off-diagonal test distinguishes the two placements of the drift adjoint. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

/-- A single jump with total intensity diag(0,4). -/
def probeJump (_ : Unit) : Obs (Fin 2) := Matrix.single 1 1 2

/-- The imaginary part is supported only on the second basis vector. -/
def probeK : Obs (Fin 2) := Matrix.single 1 1 (2 + Complex.I)

theorem probe_balance :
    probeK + probeKᴴ = ∑ i, (probeJump i)ᴴ * probeJump i := by
  simp only [probeK, probeJump, Fintype.sum_unique, conjTranspose_single,
    single_mul_single_same, ← Matrix.single_add]
  congr 1
  simp
  ring

theorem probe_not_hermitian : probeK ≠ probeKᴴ := by
  intro h
  have he := congrArg (fun M : Obs (Fin 2) => (M 1 1).im) h
  norm_num [probeK, Complex.star_def] at he

theorem probe_not_complete : ¬ KrausComplete probeJump := by
  intro h
  have he := congrArg (fun M : Obs (Fin 2) => M 0 0) (probe_balance.trans h)
  norm_num [probeK, Matrix.single] at he

theorem probe_entries :
    let A : Obs (Fin 2) := Matrix.single 0 1 1
    let a := (genMap probeJump probeK A) 0 1
    let b := (preGenMap probeJump probeK A) 0 1
    a = -(2 + Complex.I) ∧ b = -(2 - Complex.I) ∧ a ≠ b := by
  intro A a b
  have ha : a = -(2 + Complex.I) := by
    simp [a, A, genMap_apply, krausMap_apply, probeJump, probeK, Matrix.mul_apply,
      Matrix.single]
  have hb : b = -(2 - Complex.I) := by
    simp [b, A, preGenMap_apply, preKrausMap_apply, probeJump, probeK, Matrix.mul_apply,
      Matrix.single, sub_eq_add_neg]
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  refine ⟨ha, hb, ?_⟩
  rw [ha, hb]
  intro h
  have he := congrArg Complex.im h
  norm_num at he

end StationaryStates.Common
