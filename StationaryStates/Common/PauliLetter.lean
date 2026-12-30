import StationaryStates.Batch52

/-! The identity and the three standard Hermitian Pauli letters in
the computational basis. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {p : ℕ}

def pauliLetter (a : Fin 4) : Obs (Fin 2) :=
  ![(1 : Obs (Fin 2)), !![0,1;1,0],
    !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]] a

theorem pauliLetter_zero : pauliLetter 0 = 1 := rfl

theorem pauliLetter_hermitian (a : Fin 4) : (pauliLetter a).IsHermitian := by
  ext i j : 2
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliLetter, Matrix.one_apply, Complex.star_def]

theorem pauliLetter_square (a : Fin 4) : pauliLetter a * pauliLetter a = 1 := by
  ext i j : 2
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliLetter, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Complex.I_mul_I]

theorem pauliLetter_trace_mul (a b : Fin 4) :
    (pauliLetter a * pauliLetter b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [pauliLetter, Matrix.trace, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Complex.I_mul_I]

end StationaryStates.Common
