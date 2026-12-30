import StationaryStates.Common.TimeBasis
import StationaryStates.Common.BoxInner

/-! The finite-box balance identities for the original time-integral generators. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian) (S : α → Obs ι)

theorem timeGen_dual :
    IsTraceDual (timeGen β κ hκ H hH S) (timePreGen β κ hκ H hH S) := by
  rw [timeGen_eq_boxGen, timePreGen_eq_boxPreGen]
  exact boxGen_dual β κ H hH S

theorem timeGen_one : timeGen β κ hκ H hH S 1 = 0 := by
  rw [timeGen_eq_boxGen, boxGen_one]

include hH hκ in
/-- The sum of squares agrees with the drift sum after integration. -/
theorem boxR_jump_integral :
    boxR β κ H S = ∑ a, ∫ s, gaussianKernel s •
      ((boxJump β κ s H (S a))ᴴ * boxJump β κ s H (S a)) := by
  have h := timeGen_one β κ hκ H hH S
  simp only [timeGen_apply, Matrix.mul_one, Matrix.one_mul] at h
  rw [← boxK_add_adjoint β κ hκ H hH S]
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp h)).symm

variable [Nonempty ι]

include hκ in
theorem boxJump_balance (s : ℝ) (A : Obs ι) (hA : A.IsHermitian) :
    let Q := CFC.sqrt (boxGibbs β H hH).mat
    boxJump β κ s H A * Q = Q * (boxJump β κ s H A)ᴴ := by
  intro Q
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  simp only [Q, map_mul, basisChange_adjoint, boxGibbs_sqrt_basis,
    boxJump_basis β κ hκ s H hH _ _ (box_diagonal H hH)]
  exact energyJump_balance β κ s hH.eigenvalues _ (basisChange_hermitian _ hA)

include hκ in
theorem boxK_balance :
    let Q := CFC.sqrt (boxGibbs β H hH).mat
    boxK β κ H S * Q = Q * (boxK β κ H S)ᴴ := by
  intro Q
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  simp only [Q, map_mul, basisChange_adjoint, boxGibbs_sqrt_basis,
    boxK_basis β κ hκ H hH _ _ (box_diagonal H hH)]
  exact energyK_balance β κ hH.eigenvalues _

variable (hS : ∀ a, (S a).IsHermitian)
include hS

theorem timePreGen_sandwich (X : Obs ι) :
    let Q := CFC.sqrt (boxGibbs β H hH).mat
    timePreGen β κ hκ H hH S (Q * X * Q) = Q * timeGen β κ hκ H hH S X * Q := by
  rw [timeGen_eq_boxGen, timePreGen_eq_boxPreGen]
  exact boxPreGen_sandwich β κ H hH S hS X

theorem timePreGen_stationary :
    timePreGen β κ hκ H hH S (boxGibbs β H hH).mat = 0 := by
  rw [timePreGen_eq_boxPreGen]
  exact boxPreGen_stationary β κ H hH S hS

theorem timeGen_kms :
    IsKMSAdjoint (boxGibbs β H hH) (timeGen β κ hκ H hH S) (timeGen β κ hκ H hH S) := by
  rw [timeGen_eq_boxGen]
  exact boxGen_kms β κ H hH S hS

theorem timeGen_kms_nonpos (A : Obs ι) :
    kmsForm (boxGibbs β H hH) A (timeGen β κ hκ H hH S A) ≤ 0 := by
  rw [timeGen_eq_boxGen]
  exact boxGen_kms_nonpos β κ H hH S hS A

end StationaryStates.Common
