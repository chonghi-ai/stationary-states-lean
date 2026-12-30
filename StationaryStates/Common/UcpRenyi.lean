import StationaryStates.Common.UcpClockForms

/-! B v4 L1836–1882. The order-two sandwiched Rényi divergence uses
ordinary trace and the inverse of the positive fourth root. The argument
may be singular. Only the reference density must be faithful. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] (γ : Density ι) (hγ : γ.mat.PosDef)

def renyiTwo (R : Obs ι) : ℝ :=
  let W := (CFC.sqrt (CFC.sqrt γ.mat))⁻¹
  Real.log (((W * R * W)^2).trace.re)

def renyiLift (R : Obs ι) : Obs ι :=
  (CFC.sqrt γ.mat)⁻¹ * R * (CFC.sqrt γ.mat)⁻¹

def renyiMoment (R : Obs ι) : ℝ :=
  (renyiLift γ R * R).trace.re

theorem renyiTwo_eq_log (R : Obs ι) : renyiTwo γ R = Real.log (renyiMoment γ R) := by
  let W := (CFC.sqrt (CFC.sqrt γ.mat))⁻¹
  have he : W * W = (CFC.sqrt γ.mat)⁻¹ := by
    rw [show W = (CFC.sqrt (CFC.sqrt γ.mat))⁻¹ from rfl, ← Matrix.mul_inv_rev,
      CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg _)]
  change Real.log (((W * R * W)^2).trace.re) = _
  rw [renyiMoment, renyiLift, ← he, sq, ← Matrix.mul_assoc _ (W * R) W,
    Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem renyiLift_hermitian {R : Obs ι} (hR : R.IsHermitian) :
    (renyiLift γ R).IsHermitian := by
  show (renyiLift γ R)ᴴ = _
  rw [renyiLift, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (CFC.sqrt_nonneg γ.mat).posSemidef.isHermitian.inv.eq, hR.eq, Matrix.mul_assoc]

include hγ

theorem renyiLift_sandwich (R : Obs ι) :
    CFC.sqrt γ.mat * renyiLift γ R * CFC.sqrt γ.mat = R := by
  have h : IsUnit (CFC.sqrt γ.mat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hγ.isStrictlyPositive.sqrt.posDef.isUnit
  rw [renyiLift, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ h,
    Matrix.nonsing_inv_mul_cancel_right _ _ h]

theorem renyiLift_inverse (X : Obs ι) :
    renyiLift γ (CFC.sqrt γ.mat * X * CFC.sqrt γ.mat) = X := by
  have h : IsUnit (CFC.sqrt γ.mat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hγ.isStrictlyPositive.sqrt.posDef.isUnit
  rw [renyiLift, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ h,
    Matrix.mul_nonsing_inv_cancel_right _ _ h]

theorem renyiLift_one_pair (ρ : Density ι) :
    kmsForm γ 1 (renyiLift γ ρ.mat) = 1 := by
  rw [kmsForm, renyiLift_sandwich γ hγ, Matrix.conjTranspose_one, Matrix.one_mul, ρ.normalized]

theorem renyiLift_pair (ρ : Density ι) :
    (kmsForm γ (renyiLift γ ρ.mat) (renyiLift γ ρ.mat)).re = renyiMoment γ ρ.mat := by
  rw [kmsForm, renyiLift_sandwich γ hγ, (renyiLift_hermitian γ ρ.positive.isHermitian).eq]
  rfl

theorem renyiLift_flow (L P : Obs ι →ₗ[ℂ] Obs ι)
    (hs : ∀ X, P (CFC.sqrt γ.mat * X * CFC.sqrt γ.mat) =
      CFC.sqrt γ.mat * L X * CFC.sqrt γ.mat) (t : ℝ) (R : Obs ι) :
    renyiLift γ (opExp t P R) = opExp t L (renyiLift γ R) := by
  have h := opExp_sandwich t L P _ hs (renyiLift γ R)
  rw [renyiLift_sandwich γ hγ] at h
  rw [h, renyiLift_inverse γ hγ]

end StationaryStates.Common
