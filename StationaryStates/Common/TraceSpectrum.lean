import StationaryStates.Common.WeightedEntries

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Trace norm with the unnormalized trace, including singular inputs. -/
def matrixTraceNorm (A : Obs ι) : ℝ := (CFC.sqrt (Aᴴ * A)).trace.re

theorem matrixTraceNorm_positive (A : Obs ι) (ha : A.PosSemidef) :
    matrixTraceNorm A = A.trace.re := by
  rw [matrixTraceNorm, ha.isHermitian.eq, CFC.sqrt_mul_self A ha.nonneg]

theorem matrixTraceNorm_spectral (A : Obs ι) (ha : A.IsHermitian) :
    matrixTraceNorm A = ∑ i, |ha.eigenvalues i| := by
  have hp := posSemidef_conjTranspose_mul_self A
  let U := ha.eigenvectorUnitary
  have hsq : CFC.sqrt (basisChange U (Aᴴ * A)) =
      diagonal (fun i => ((|ha.eigenvalues i| : ℝ) : ℂ)) := by
    have hn : 0 ≤ basisChange U (Aᴴ * A) :=
      (hp.conjTranspose_mul_mul_same (U : Obs ι)).nonneg
    refine (CFC.sqrt_eq_iff _ _ hn (PosSemidef.diagonal (fun i =>
      Complex.nonneg_iff.mpr ⟨abs_nonneg _,rfl⟩)).nonneg).mpr ?_
    rw [diagonal_mul_diagonal,map_mul,ha.eq,box_diagonal A ha,diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,←sq,sq_abs,sq]
  rw [matrixTraceNorm,← basisChange_trace U,basisChange_sqrt U hp,hsq,trace_diagonal,
      ← Complex.ofReal_sum, Complex.ofReal_re]

theorem matrixTraceNorm_nonneg (A : Obs ι) : 0 ≤ matrixTraceNorm A :=
  (Complex.nonneg_iff.mp (CFC.sqrt_nonneg (Aᴴ * A)).posSemidef.trace_nonneg).1

theorem matrixTraceNorm_pair (A : Obs ι) (ha : A.IsHermitian) (X : Obs ι) :
    ‖(A * X).trace‖ ≤ matrixTraceNorm A * ‖X‖ := by
  rw [← basisChange_trace ha.eigenvectorUnitary,map_mul,box_diagonal A ha,
    matrixTraceNorm_spectral A ha, Finset.sum_mul,Matrix.trace]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [diag_apply,diagonal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (coordinate_entry_bound _ i i).trans (basisChange_isometry _ X).le

theorem density_trace_bound (ρ : Density ι) (A : Obs ι) : ‖(ρ.mat * A).trace‖ ≤ ‖A‖ := by
  have h := matrixTraceNorm_pair ρ.mat ρ.positive.isHermitian A
  rwa [matrixTraceNorm_positive _ ρ.positive,ρ.normalized, Complex.one_re,one_mul] at h

end StationaryStates.Common
