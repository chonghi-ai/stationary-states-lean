import StationaryStates.Batch11

/-! A non-diagonal Hamiltonian with a genuinely complex eigenbasis.
The columns mix both coordinates and have energies 1 and -1, respectively. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

def probeH : Obs (Fin 2) := !![0, -Complex.I; Complex.I, 0]

theorem probeH_hermitian : probeH.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [probeH, Complex.star_def]

theorem probeH_offdiag : probeH 0 1 ≠ 0 := by
  norm_num [probeH]

def probeU : unitary (Obs (Fin 2)) :=
  let a : ℂ := ⟨1 / 2, 1 / 2⟩
  let b : ℂ := ⟨-1 / 2, 1 / 2⟩
  ⟨!![a, a; b, -b], by
    rw [Unitary.mem_iff]
    constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      norm_num [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, a, b]⟩

theorem probeU_nonreal : ((probeU : Obs (Fin 2)) 0 0).im ≠ 0 := by
  norm_num [probeU]

theorem probeU_diagonalizes :
    (probeU : Obs (Fin 2))ᴴ * probeH * (probeU : Obs (Fin 2)) =
      diagonal (fun i => ((![1, -1] : Fin 2 → ℝ) i : ℂ)) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [probeU, probeH, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      Complex.star_def, Complex.mul_re, Complex.mul_im]

end StationaryStates.Common
