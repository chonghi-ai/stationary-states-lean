import StationaryStates.Batch39

/-! Finite local terms. Values outside x ∈ D ⊆ Y are never constrained or used.
All structural assumptions concern individual generators in their ambient algebra. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

abbrev FiniteSystem (d q : ℕ) :=
  (Y : Finset (Fin d → ℤ)) → Finset (Fin d → ℤ) → (Fin d → ℤ) →
    LocalObs Y q →ₗ[ℂ] LocalObs Y q

variable {d q : ℕ} (T : FiniteSystem d q)

def SystemSupport : Prop :=
  ∀ Y D, ∀ h : D ⊆ Y, ∀ x ∈ D, BoxSupported h (T Y D x)

def SystemKillsOne : Prop :=
  ∀ Y D, D ⊆ Y → ∀ x ∈ D, T Y D x 1 = 0

def SystemBound (M₀ : ℝ) : Prop :=
  ∀ Y D, D ⊆ Y → ∀ x ∈ D, ‖(T Y D x).toContinuousLinearMap‖ ≤ M₀

def SystemCompatible : Prop :=
  ∀ Y W D, ∀ h : W ⊆ Y, D ⊆ W → ∀ x ∈ D, ∀ A : LocalObs W q,
    T Y D x (regionEmbed h q A) = regionEmbed h q (T W D x A)

def SystemLocality (e : ℕ → ℝ) : Prop :=
  ∀ Y D D' : Finset (Fin d → ℤ), D ⊆ D' → D' ⊆ Y → ∀ x ∈ D, ∀ i : ℕ, 1 ≤ i →
    (∀ z ∈ D' \ D, (i : ℝ) ≤ dist z x) →
    ‖(T Y D' x - T Y D x).toContinuousLinearMap‖ ≤ e i

end StationaryStates.Common
