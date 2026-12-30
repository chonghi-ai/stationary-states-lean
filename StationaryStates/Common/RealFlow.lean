import StationaryStates.Batch12

/-! Real-time evolution of a finite Hamiltonian with the positive phase on the left. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def boxEvolution (H : Obs ι) (t : ℝ) (A : Obs ι) : Obs ι :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * A *
    NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)

/-- Evaluate the positive-time matrix exponential in any diagonalizing basis. -/
theorem boxPhase_diagonal (H : Obs ι) (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ))) (t : ℝ) :
    basisChange U (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) =
      diagonal (fun i => Complex.exp (Complex.I * (t : ℂ) * (E i : ℂ))) := by
  have hconj (M : Obs ι) :
      basisChange U (NormedSpace.exp M) = NormedSpace.exp (basisChange U M) :=
    (NormedSpace.exp_units_conj' (Unitary.toUnits U) M).symm
  have hdiag (v : ι → ℂ) : NormedSpace.exp (diagonal v) = diagonal (NormedSpace.exp v) := by
    simp_rw [NormedSpace.exp_eq_tsum_rat, diagonal_pow, ← diagonal_smul, ← diagonal_tsum]
  rw [hconj, map_smul, hd, ← diagonal_smul, hdiag]
  apply congrArg diagonal
  funext i
  simp only [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]

/-- Row energy minus column energy, with no assumption on multiplicities. -/
theorem boxEvolution_entry (H : Obs ι) (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ))) (t : ℝ) (A : Obs ι) (i j : ι) :
    basisChange U (boxEvolution H t A) i j =
      Complex.exp (Complex.I * (t : ℂ) * ((E i - E j : ℝ) : ℂ)) * basisChange U A i j := by
  have hneg := boxPhase_diagonal H E U hd (-t)
  simp only [Complex.ofReal_neg, mul_neg, neg_mul] at hneg
  rw [boxEvolution, map_mul, map_mul, boxPhase_diagonal H E U hd, hneg,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Complex.ofReal_sub, mul_sub, sub_eq_add_neg,
    Complex.exp_add]
  ring

end StationaryStates.Common
