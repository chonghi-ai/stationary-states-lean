import StationaryStates.Batch16

/-! Adjoint and intertwining relations for every power in the exponential series. -/
noncomputable section
namespace StationaryStates.Common

variable {ι : Type} [Fintype ι] (L P : Obs ι →ₗ[ℂ] Obs ι)

theorem clock_pow_dual (h : IsTraceDual L P) (n : ℕ) : IsTraceDual (L ^ n) (P ^ n) := by
  induction n with
  | zero =>
    intro ρ A
    rw [pow_zero, pow_zero]
    rfl
  | succ n ih =>
    intro ρ A
    rw [pow_succ' P, pow_succ L]
    exact (h ((P ^ n) ρ) A).trans (ih ρ (L A))

theorem clock_pow_sandwich (Q : Obs ι) (h : ∀ X, P (Q * X * Q) = Q * L X * Q)
    (n : ℕ) (X : Obs ι) :
    (P ^ n) (Q * X * Q) = Q * (L ^ n) X * Q := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ n ih =>
    rw [pow_succ' P, pow_succ' L]
    exact (congrArg P ih).trans (h ((L ^ n) X))

variable [DecidableEq ι]

theorem clock_pow_kms (γ : Density ι) (h : IsKMSAdjoint γ L L) (n : ℕ) :
    IsKMSAdjoint γ (L ^ n) (L ^ n) := by
  induction n with
  | zero =>
    intro X Y
    rw [pow_zero]
    rfl
  | succ n ih =>
    intro X Y
    conv_lhs => rw [pow_succ']
    conv_rhs => rw [pow_succ]
    exact (h X ((L ^ n) Y)).trans (ih (L X) Y)

end StationaryStates.Common
