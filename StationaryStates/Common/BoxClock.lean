import StationaryStates.Common.ExpBalance

/-! Exponential and clock difference at one site. The maps on the trace side
are defined using the exponential of the actual trace predual. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped MatrixOrder

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian) (S : α → Obs ι)

def clockUpdate (θ : ℝ) : Obs ι →ₗ[ℂ] Obs ι :=
  opExp θ (timeGen β κ hκ H hH S)

def clockPreUpdate (θ : ℝ) : Obs ι →ₗ[ℂ] Obs ι :=
  opExp θ (timePreGen β κ hκ H hH S)

def clockDiff (θ : ℝ) : Obs ι →ₗ[ℂ] Obs ι :=
  clockUpdate β κ hκ H hH S θ - LinearMap.id

def clockPreDiff (θ : ℝ) : Obs ι →ₗ[ℂ] Obs ι :=
  clockPreUpdate β κ hκ H hH S θ - LinearMap.id

theorem clock_at_zero :
    clockUpdate β κ hκ H hH S 0 = LinearMap.id ∧
    clockPreUpdate β κ hκ H hH S 0 = LinearMap.id ∧
    clockDiff β κ hκ H hH S 0 = 0 ∧ clockPreDiff β κ hκ H hH S 0 = 0 := by
  simp only [clockDiff, clockPreDiff, clockUpdate, clockPreUpdate, opExp_zero, sub_self, and_self]

variable (θ : ℝ)

theorem clockUpdate_dual :
    IsTraceDual (clockUpdate β κ hκ H hH S θ) (clockPreUpdate β κ hκ H hH S θ) :=
  opExp_dual θ _ _ (timeGen_dual β κ hκ H hH S)

theorem clockUpdate_one : clockUpdate β κ hκ H hH S θ 1 = 1 :=
  opExp_fixed θ _ 1 (timeGen_one β κ hκ H hH S)

variable [Nonempty ι] (hS : ∀ a, (S a).IsHermitian)
include hS

theorem clockPreUpdate_stationary :
    clockPreUpdate β κ hκ H hH S θ (boxGibbs β H hH).mat = (boxGibbs β H hH).mat :=
  opExp_fixed θ _ _ (timePreGen_stationary β κ hκ H hH S hS)

theorem clockPreUpdate_sandwich (X : Obs ι) :
    let Q := CFC.sqrt (boxGibbs β H hH).mat
    clockPreUpdate β κ hκ H hH S θ (Q * X * Q) = Q * clockUpdate β κ hκ H hH S θ X * Q :=
  opExp_sandwich θ _ _ _ (timePreGen_sandwich β κ hκ H hH S hS) X

theorem clockUpdate_kms :
    IsKMSAdjoint (boxGibbs β H hH) (clockUpdate β κ hκ H hH S θ) (clockUpdate β κ hκ H hH S θ) :=
  opExp_kms θ _ _ (timeGen_kms β κ hκ H hH S hS)

end StationaryStates.Common
