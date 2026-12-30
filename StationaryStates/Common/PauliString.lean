import StationaryStates.Common.PauliLetter

/-! Pauli strings, including identity. Factoring the finite matrix
products over independent spin assignments gives the exact Hilbert-Schmidt
normalization, with no implicit scalar. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {p : ℕ}

def pauliTensor (M : Fin p → Obs (Fin 2)) : Obs (Fin p → Fin 2) :=
  Matrix.of fun σ τ => ∏ i, M i (σ i) (τ i)

def pauliString (u : Fin p → Fin 4) : Obs (Fin p → Fin 2) :=
  pauliTensor (fun i => pauliLetter (u i))

theorem pauliTensor_mul (M N : Fin p → Obs (Fin 2)) :
    pauliTensor M * pauliTensor N = pauliTensor (fun i => M i * N i) := by
  ext σ τ : 2
  simp only [pauliTensor, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin p => Fin 2)
    (fun i r => M i (σ i) r * N i r (τ i))).symm

theorem pauliTensor_one : pauliTensor (fun _ : Fin p => 1) = 1 := by
  ext σ τ : 2
  simp [pauliTensor, Matrix.one_apply, Finset.prod_ite_zero, funext_iff]

theorem pauliTensor_trace (M : Fin p → Obs (Fin 2)) :
    (pauliTensor M).trace = ∏ i, (M i).trace :=
  (Fintype.prod_sum (κ := fun _ : Fin p => Fin 2) (fun i r => M i r r)).symm

theorem pauliString_zero : pauliString (0 : Fin p → Fin 4) = 1 := pauliTensor_one

theorem pauliString_hermitian (u : Fin p → Fin 4) : (pauliString u).IsHermitian := by
  ext σ τ : 2
  simp only [pauliString, pauliTensor, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg (fun M : Obs (Fin 2) => M (σ i) (τ i)) (pauliLetter_hermitian (u i)).eq

theorem pauliString_square (u : Fin p → Fin 4) : pauliString u * pauliString u = 1 := by
  rw [pauliString, pauliTensor_mul]
  simp only [pauliLetter_square, pauliTensor_one]

theorem pauliString_trace_mul (u v : Fin p → Fin 4) :
    (pauliString u * pauliString v).trace = if u = v then (2:ℂ)^p else 0 := by
  rw [pauliString, pauliString, pauliTensor_mul, pauliTensor_trace]
  simp [pauliLetter_trace_mul, Finset.prod_ite_zero, funext_iff]

theorem pauliString_traceless {u : Fin p → Fin 4} (hu : u ≠ 0) : (pauliString u).trace = 0 := by
  simpa only [pauliString_zero, mul_one, if_neg hu] using pauliString_trace_mul u 0

end StationaryStates.Common
