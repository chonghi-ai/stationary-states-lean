import StationaryStates.Common.OrbitJensen

/-! Compare partition functions by summing Jensen bounds in an
eigenbasis of the unperturbed Hamiltonian. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def spectralPoint (U : unitary (Obs ι)) (i : ι) : Density ι where
  mat := (basisChange U).symm (single i i 1)
  positive := by
    have hp : (single i i 1 : Obs ι).PosSemidef := by
      have h := posSemidef_conjTranspose_mul_self (single i i 1 : Obs ι)
      rwa [conjTranspose_single, star_one, single_mul_single_same, one_mul] at h
    exact hp.mul_mul_conjTranspose_same (U : Obs ι)
  normalized := (basisChange_symm_trace U _).trans (trace_single_eq_same i 1)

theorem spectralPoint_sum (U : unitary (Obs ι)) :
    ∑ i, (spectralPoint U i).mat = 1 := by
  simp only [spectralPoint, ← map_sum, sum_single_one, map_one]

theorem spectralPoint_mean (A : Obs ι) (ha : A.IsHermitian) (i : ι) :
    ((spectralPoint ha.eigenvectorUnitary i).mat * A).trace.re = ha.eigenvalues i := by
  rw [← basisChange_trace ha.eigenvectorUnitary, map_mul, spectralPoint,
    StarAlgEquiv.apply_symm_apply, box_diagonal A ha, trace_single_mul, diagonal_apply_eq,
    one_smul, Complex.ofReal_re]

theorem thermal_partition_perturb (β : ℝ) (hβ : 0 ≤ β)
    (H K : Obs ι) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (D : ℝ) (hd : ‖H-K‖ ≤ D) :
    gibbsZ β hK.eigenvalues * Real.exp (-β*D) ≤ gibbsZ β hH.eigenvalues := by
  conv_lhs => rw [gibbsZ, Finset.sum_mul]
  refine (Finset.sum_le_sum fun i _ =>
    density_exp_perturb (spectralPoint hK.eigenvectorUnitary i)
      β hβ H K hH _ (spectralPoint_mean K hK i) D hd).trans_eq ?_
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, spectralPoint_sum,
    Matrix.one_mul, thermalTrace_eq β H _ _ (box_diagonal H hH), Complex.ofReal_re]

end StationaryStates.Common
