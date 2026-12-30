import StationaryStates.Batch11

/-! The matrix exponential of a finite Hamiltonian in any diagonalizing frame. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.Operator

/-- Conjugate the actual exponential and evaluate the diagonal power series. -/
theorem thermalExp_diagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (H : Obs ι) (E : ι → ℝ) (U : unitary (Obs ι))
    (h : (U : Obs ι)ᴴ * H * (U : Obs ι) = diagonal (fun i => (E i : ℂ))) :
    (U : Obs ι)ᴴ * NormedSpace.exp ((-(β : ℂ)) • H) * (U : Obs ι) =
      diagonal (fun i => (Real.exp (-β * E i) : ℂ)) := by
  have hconj (M : Obs ι) :
      (U : Obs ι)ᴴ * NormedSpace.exp M * (U : Obs ι) =
      NormedSpace.exp ((U : Obs ι)ᴴ * M * (U : Obs ι)) :=
    (NormedSpace.exp_units_conj' (Unitary.toUnits U) M).symm
  have hd (v : ι → ℂ) : NormedSpace.exp (diagonal v) = diagonal (NormedSpace.exp v) := by
    simp_rw [NormedSpace.exp_eq_tsum_rat, diagonal_pow, ← diagonal_smul, ← diagonal_tsum]
  rw [hconj, Matrix.mul_smul, Matrix.smul_mul, h, ← diagonal_smul, hd]
  apply congrArg diagonal
  funext i
  simp only [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.exp_eq_exp_ℂ]

end StationaryStates.Common
