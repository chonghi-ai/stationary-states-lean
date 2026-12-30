import StationaryStates.Common.UcpFluxNorm
import StationaryStates.Common.UcpPredual

/-! A one-sided trace test for a positive observable. The quadratic gain
is kept nonnegative, and only the cross terms are estimated in norm. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def fluxTest (Y : Obs ι) : Obs ι →L[ℝ] ℝ :=
  Complex.reCLM.comp
    (((Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mulLeft ℂ Y)).restrictScalars ℝ).toContinuousLinearMap

theorem fluxTest_apply (Y X : Obs ι) : fluxTest Y X = (Y * X).trace.re := rfl

theorem fluxTest_nonneg (Y X : Obs ι) (hy : Y.PosSemidef) (hx : X.PosSemidef) :
    0 ≤ fluxTest Y X := (Complex.nonneg_iff.mp (posSemidef_trace_product hy hx)).1

theorem fluxTest_right (ρ : Density ι) (Y X : Obs ι) (hy : Y.IsHermitian) :
    |fluxTest Y (X * CFC.sqrt ρ.mat)| ≤ hsNorm (Y * CFC.sqrt ρ.mat) * hsNorm X := by
  rw [fluxTest_apply,← mul_assoc,Matrix.trace_mul_cycle]
  have h := hsNorm_pair (Y * CFC.sqrt ρ.mat) X
  rw [conjTranspose_mul,hy.eq,(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq] at h
  exact (Complex.abs_re_le_norm _).trans h

theorem fluxTest_left (ρ : Density ι) (Y X : Obs ι) :
    |fluxTest Y (CFC.sqrt ρ.mat * X)| ≤ hsNorm (Y * CFC.sqrt ρ.mat) * hsNorm X := by
  rw [fluxTest_apply,← mul_assoc]
  exact (Complex.abs_re_le_norm _).trans (hsNorm_trace_pair _ _)

theorem fluxTest_halfJump (ρ : Density ι) (Y L : Obs ι) (hy : Y.PosSemidef)
    {ℓ : ℝ} (hl : ‖L‖ ≤ ℓ) :
    -(2 * hsNorm (Y * CFC.sqrt ρ.mat) * ℓ) * hsNorm (halfDifference ρ L) ≤
      fluxTest Y (halfJump ρ L) := by
  let D := halfDifference ρ L
  let R := CFC.sqrt ρ.mat
  have hg := fluxTest_nonneg Y (D * Dᴴ) hy (posSemidef_self_mul_conjTranspose D)
  have hm : hsNorm (D * L) ≤ hsNorm D * ℓ :=
    (hsNorm_mul_le_right D L).trans (mul_le_mul_of_nonneg_left hl (hsNorm_nonneg _))
  have ha := (fluxTest_right ρ Y (D * L) hy.isHermitian).trans
    (mul_le_mul_of_nonneg_left hm (hsNorm_nonneg _))
  have hb := (fluxTest_left ρ Y (D * L)ᴴ).trans (mul_le_mul_of_nonneg_left
    ((hsNorm_adjoint _).le.trans hm) (hsNorm_nonneg _))
  rw [conjTranspose_mul,← mul_assoc R] at hb
  change -(2 * hsNorm (Y * R) * ℓ) * hsNorm D ≤
    fluxTest Y (D * Dᴴ + D * L * R + R * Lᴴ * Dᴴ)
  rw [map_add,map_add]
  unfold R at *
  linarith only [hg,(abs_le.mp ha).1,(abs_le.mp hb).1]

theorem fluxTest_halfDrift (ρ : Density ι) (Y K : Obs ι) (hy : Y.IsHermitian) :
    -(2 * hsNorm (Y * CFC.sqrt ρ.mat)) * hsNorm (halfDifference ρ K) ≤
      -fluxTest Y (halfDifference ρ K * CFC.sqrt ρ.mat) +
        fluxTest Y (CFC.sqrt ρ.mat * halfDifference ρ K) := by
  linarith only [(abs_le.mp (fluxTest_right ρ Y (halfDifference ρ K) hy)).2,
    (abs_le.mp (fluxTest_left ρ Y (halfDifference ρ K))).1]

theorem fluxTest_drift (ρ : Density ι) (Y K : Obs ι) (hy : Y.IsHermitian) :
    fluxTest Y (K * ρ.mat) + fluxTest Y (ρ.mat * Kᴴ) ≤ 2 * ‖K‖ * hsNorm (Y * CFC.sqrt ρ.mat) := by
  have hu := (fluxTest_right ρ Y (K * CFC.sqrt ρ.mat) hy).trans
    (mul_le_mul_of_nonneg_left (hsNorm_sqrt_density ρ K) (hsNorm_nonneg _))
  have hv := (fluxTest_left ρ Y (CFC.sqrt ρ.mat * Kᴴ)).trans
    (mul_le_mul_of_nonneg_left (hsNorm_sqrt_density_left ρ Kᴴ) (hsNorm_nonneg _))
  rw [mul_assoc K,CFC.sqrt_mul_sqrt_self _ ρ.positive.nonneg] at hu
  rw [← mul_assoc (CFC.sqrt ρ.mat),CFC.sqrt_mul_sqrt_self _ ρ.positive.nonneg,
    Matrix.l2_opNorm_conjTranspose] at hv
  linarith only [(abs_le.mp hu).2,(abs_le.mp hv).2]

end StationaryStates.Common
