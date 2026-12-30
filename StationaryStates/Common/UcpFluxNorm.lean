import StationaryStates.Common.UcpDefectTrace
import StationaryStates.Common.HalfDifference

/-! Operator and Hilbert–Schmidt norm estimates for the one-site flux. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι]

theorem hsNorm_nonneg (A : Obs ι) : 0 ≤ hsNorm A := Real.sqrt_nonneg _

theorem hsNorm_sq (A : Obs ι) : hsNorm A ^ 2 = hsSquared A :=
  Real.sq_sqrt (hsSquared_nonneg A)

theorem hsNorm_trace_pair (X Y : Obs ι) : ‖(X * Y).trace‖ ≤ hsNorm X * hsNorm Y := by
  simpa only [conjTranspose_conjTranspose,hsNorm_adjoint] using hsNorm_pair Xᴴ Y

theorem hsNorm_add_le (X Y : Obs ι) : hsNorm (X+Y) ≤ hsNorm X + hsNorm Y := by
  rw [← hsVector_norm,← hsVector_norm,← hsVector_norm,map_add]
  exact norm_add_le _ _

theorem hsNorm_smul (c : ℂ) (X : Obs ι) : hsNorm (c • X) = ‖c‖ * hsNorm X := by
  rw [← hsVector_norm,← hsVector_norm,map_smul,norm_smul]

variable [DecidableEq ι]

theorem hsNorm_mul_le_left (X Y : Obs ι) : hsNorm (X * Y) ≤ ‖X‖ * hsNorm Y := by
  have hp := posSemidef_self_mul_conjTranspose Y
  have h := matrixTraceNorm_pair (Y * Yᴴ) hp.isHermitian (Xᴴ * X)
  rw [matrixTraceNorm_positive _ hp,Matrix.l2_opNorm_conjTranspose_mul_self,
    Matrix.trace_mul_comm Y Yᴴ] at h
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (norm_nonneg _) (hsNorm_nonneg _),?_⟩
  rw [mul_pow,hsNorm_sq,hsSquared,hsSquared,conjTranspose_mul,
    ← mul_assoc, Matrix.trace_mul_cycle, ← mul_assoc Y, mul_assoc (Y * Yᴴ),sq,mul_comm]
  exact (Complex.re_le_norm _).trans h

theorem hsNorm_mul_le_right (X Y : Obs ι) : hsNorm (X * Y) ≤ hsNorm X * ‖Y‖ := by
  rw [← hsNorm_adjoint (X * Y),conjTranspose_mul]
  simpa only [Matrix.l2_opNorm_conjTranspose,hsNorm_adjoint,mul_comm ‖Y‖] using
    hsNorm_mul_le_left Yᴴ Xᴴ

theorem hsNorm_density_sq (ρ : Density ι) (Y : Obs ι) (hy : Y.IsHermitian) :
    hsNorm (Y * CFC.sqrt ρ.mat) ^ 2 = (ρ.mat * (Y^2)).trace.re := by
  rw [hsNorm_sq,hsSquared,conjTranspose_mul,hy.eq,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
    ← mul_assoc,Matrix.trace_mul_cycle,← mul_assoc (CFC.sqrt ρ.mat),
    CFC.sqrt_mul_sqrt_self _ ρ.positive.nonneg,mul_assoc,sq]

end StationaryStates.Common
