import StationaryStates.Batch17

/-! Finite sums on one common matrix algebra, with one shared Gibbs pairing. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι ξ : Type} [Fintype ι] [Fintype ξ]
variable (M P : ξ → Obs ι →ₗ[ℂ] Obs ι)

theorem sumMap_dual (h : ∀ i, IsTraceDual (M i) (P i)) :
    IsTraceDual (∑ i, M i) (∑ i, P i) := by
  intro ρ A
  rw [LinearMap.sum_apply, LinearMap.sum_apply, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.trace_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i _ => h i ρ A

omit [Fintype ι] in
theorem sumMap_kill (A : Obs ι) (h : ∀ i, M i A = 0) : (∑ i, M i) A = 0 := by
  rw [LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => h i

theorem sumMap_sandwich (Q : Obs ι) (h : ∀ i X, P i (Q * X * Q) = Q * M i X * Q)
    (X : Obs ι) : (∑ i, P i) (Q * X * Q) = Q * (∑ i, M i) X * Q := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h i X

variable [DecidableEq ι] (γ : Density ι)

theorem sumMap_kms (h : ∀ i, IsKMSAdjoint γ (M i) (M i)) :
    IsKMSAdjoint γ (∑ i, M i) (∑ i, M i) := by
  intro A B
  simp only [LinearMap.sum_apply, kmsForm, Matrix.conjTranspose_sum,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i _ => h i A B

theorem sumMap_nonpos (h : ∀ i A, kmsForm γ A (M i A) ≤ 0) (A : Obs ι) :
    kmsForm γ A ((∑ i, M i) A) ≤ 0 := by
  simp only [LinearMap.sum_apply, kmsForm, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  exact Finset.sum_nonpos fun i _ => h i A

end StationaryStates.Common
