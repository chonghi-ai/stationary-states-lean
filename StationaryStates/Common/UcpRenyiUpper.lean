import StationaryStates.Common.UcpRenyiTrace

/-! A universal bound by the norm of the inverse density. No lower
bound on the spectrum of the input state is required. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem hermitian_norm_le_traceNorm (A : Obs ι) (ha : A.IsHermitian) :
    ‖A‖ ≤ matrixTraceNorm A := by
  have hn := matrixTraceNorm_nonneg A
  rw [← basisChange_isometry ha.eigenvectorUnitary, box_diagonal A ha, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hn).mpr fun i => ?_
  rw [matrixTraceNorm_spectral A ha, Complex.norm_real, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |ha.eigenvalues j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ _)

theorem density_opNorm_le (ρ : Density ι) : ‖ρ.mat‖ ≤ 1 := by
  have h := hermitian_norm_le_traceNorm ρ.mat ρ.positive.isHermitian
  rwa [matrixTraceNorm_positive _ ρ.positive, ρ.normalized, Complex.one_re] at h

theorem renyiLift_le_inverse (γ ρ : Density ι) :
    ‖renyiLift γ ρ.mat‖ ≤ ‖γ.mat⁻¹‖ := by
  let W := (CFC.sqrt γ.mat)⁻¹
  have hw : Wᴴ = W := (CFC.sqrt_nonneg γ.mat).posSemidef.isHermitian.inv.eq
  have he : Wᴴ * W = γ.mat⁻¹ := by
    rw [hw]
    unfold W
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self _ γ.positive.nonneg]
  rw [← he, Matrix.l2_opNorm_conjTranspose_mul_self]
  exact (norm_mul_le (W * ρ.mat) W).trans (mul_le_mul_of_nonneg_right
    ((norm_mul_le W ρ.mat).trans (mul_le_of_le_one_right (norm_nonneg _) (density_opNorm_le ρ)))
    (norm_nonneg W))

theorem renyiMoment_le_inverse (γ ρ : Density ι) :
    renyiMoment γ ρ.mat ≤ ‖γ.mat⁻¹‖ := by
  rw [renyiMoment, Matrix.trace_mul_comm]
  exact (Complex.re_le_norm _).trans
    ((density_trace_bound ρ _).trans (renyiLift_le_inverse γ ρ))

theorem renyiTwo_le_log_inverse (γ : Density ι) (hγ : γ.mat.PosDef) (ρ : Density ι) :
    renyiTwo γ ρ.mat ≤ Real.log ‖γ.mat⁻¹‖ := by
  rw [renyiTwo_eq_log]
  exact Real.log_le_log (zero_lt_one.trans_le (renyiMoment_ge_one γ hγ ρ))
    (renyiMoment_le_inverse γ ρ)

end StationaryStates.Common
