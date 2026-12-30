import StationaryStates.Common.UcpHilbertSchmidt
import StationaryStates.Common.TraceDuality

/-! The last step from quarter-time Hilbert–Schmidt defects to the half-time
trace norm. The dual trace test is applied to i times the skew-Hermitian defect. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem hsNorm_sqrt_density (σ : Density ι) (X : Obs ι) :
    hsNorm (X * CFC.sqrt σ.mat) ≤ ‖X‖ := by
  rw [hsNorm,hsSquared,conjTranspose_mul,
    (CFC.sqrt_nonneg σ.mat).posSemidef.isHermitian.eq,
    ← mul_assoc,Matrix.trace_mul_cycle,← mul_assoc (CFC.sqrt σ.mat),CFC.sqrt_mul_sqrt_self _ σ.positive.nonneg,mul_assoc]
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _,(Complex.re_le_norm _).trans ?_⟩
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self]
  exact density_trace_bound σ _

theorem hsNorm_sqrt_density_left (σ : Density ι) (X : Obs ι) :
    hsNorm (CFC.sqrt σ.mat * X) ≤ ‖X‖ := by
  rw [← hsNorm_adjoint,conjTranspose_mul,(CFC.sqrt_nonneg σ.mat).posSemidef.isHermitian.eq]
  exact (hsNorm_sqrt_density σ Xᴴ).trans_eq (Matrix.l2_opNorm_conjTranspose _)

theorem matrixTraceNorm_skew_test (A : Obs ι) (ha : Aᴴ = -A) :
    ∃ X : Obs ι, ‖X‖ ≤ 1 ∧ ‖(A * X).trace‖ = matrixTraceNorm A := by
  have hi : (Complex.I • A).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,ha,Complex.star_def,Complex.conj_I,
      neg_smul,smul_neg,neg_neg]
  have he : (Complex.I • A)ᴴ * (Complex.I • A) = Aᴴ * A := by
    rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Complex.star_def,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  obtain ⟨X,_,hx,ht⟩ := matrixTraceNorm_dual _ hi
  have hn := congrArg norm ht
  rw [Matrix.smul_mul,Matrix.trace_smul,norm_smul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (matrixTraceNorm_nonneg _),
    matrixTraceNorm,he] at hn
  exact ⟨X,hx,hn⟩

theorem hsNorm_half_defect (σ : Density ι) (V W F : Obs ι) (hadj : Vᴴ = W) :
    matrixTraceNorm (V * σ.mat - σ.mat * W) ≤
      hsNorm (V * CFC.sqrt σ.mat - CFC.sqrt σ.mat * F) +
      hsNorm (F * CFC.sqrt σ.mat - CFC.sqrt σ.mat * W) := by
  let R := CFC.sqrt σ.mat
  let Y := V * R - R * F
  let Z := F * R - R * W
  have hskew : (V * σ.mat - σ.mat * W)ᴴ = -(V * σ.mat - σ.mat * W) := by
    rw [← hadj,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
      σ.positive.isHermitian.eq,conjTranspose_conjTranspose,neg_sub]
  obtain ⟨X,hx,ht⟩ := matrixTraceNorm_skew_test _ hskew
  have hY : ‖(Y * (R * X)).trace‖ ≤ hsNorm Y := by
    have h := hsNorm_pair Yᴴ (R * X)
    rw [conjTranspose_conjTranspose,hsNorm_adjoint] at h
    exact h.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      ((hsNorm_sqrt_density_left σ X).trans hx))
  have hZ : ‖(Z * (X * R)).trace‖ ≤ hsNorm Z := by
    have h := hsNorm_pair Zᴴ (X * R)
    rw [conjTranspose_conjTranspose,hsNorm_adjoint] at h
    exact h.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      ((hsNorm_sqrt_density σ X).trans hx))
  have he : Y * R + R * Z = V * σ.mat - σ.mat * W := by
    have hR : R * R = σ.mat := CFC.sqrt_mul_sqrt_self _ σ.positive.nonneg
    unfold Y Z
    rw [sub_mul,mul_sub,mul_assoc V,hR,mul_assoc R F,← mul_assoc R R,hR]
    abel
  rw [← ht,← he,add_mul,trace_add,mul_assoc,Matrix.trace_mul_comm (R * Z),
    ← mul_assoc X,Matrix.trace_mul_comm (X * R)]
  exact (norm_add_le _ _).trans (add_le_add hY hZ)

end StationaryStates.Common
