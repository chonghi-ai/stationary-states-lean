import StationaryStates.Common.TraceSpectrum

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matrixTraceNorm_dual (A : Obs ι) (ha : A.IsHermitian) :
    ∃ X : Obs ι, X.IsHermitian ∧ ‖X‖ ≤ 1 ∧ (A * X).trace = (matrixTraceNorm A : ℂ) := by
  let U := ha.eigenvectorUnitary
  let f := fun i => if ha.eigenvalues i < 0 then (-1 : ℂ) else 1
  let S := diagonal f
  have hS : S.IsHermitian := by
    apply isHermitian_diagonal_of_self_adjoint
    ext i
    simp only [Pi.star_apply,f]
    split <;> simp
  refine ⟨(basisChange U).symm S,?_,?_,?_⟩
  · change ((basisChange U).symm S)ᴴ = _
    rw [← basisChange_symm_adjoint,hS.eq]
  · rw [← basisChange_isometry U,StarAlgEquiv.apply_symm_apply, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    unfold f
    split <;> simp
  · rw [← basisChange_trace U,map_mul,StarAlgEquiv.apply_symm_apply,box_diagonal A ha,
        diagonal_mul_diagonal,trace_diagonal,matrixTraceNorm_spectral A ha,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f]
    split
    · rename_i h
      simp [abs_of_neg h]
    · rename_i h
      simp [abs_of_nonneg (not_lt.mp h)]

theorem matrixTraceNorm_triangle (A B : Obs ι) (ha : A.IsHermitian) (hb : B.IsHermitian) :
    matrixTraceNorm (A+B) ≤ matrixTraceNorm A + matrixTraceNorm B := by
  obtain ⟨X,_,hx,he⟩ := matrixTraceNorm_dual (A+B) (ha.add hb)
  have hf (Y : Obs ι) (hy : Y.IsHermitian) : ‖(Y * X).trace‖ ≤ matrixTraceNorm Y :=
    (matrixTraceNorm_pair Y hy _).trans
      (mul_le_of_le_one_right (matrixTraceNorm_nonneg Y) hx)
  have h := (norm_add_le (A*X).trace (B*X).trace).trans (add_le_add (hf A ha) (hf B hb))
  rwa [← Matrix.trace_add,← add_mul,he,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (matrixTraceNorm_nonneg _)] at h

end StationaryStates.Common
