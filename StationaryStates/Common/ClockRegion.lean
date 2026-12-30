import StationaryStates.Common.ClockDifference

/-! The two exponentials, their differences, and the one-site specialization.
All relations refer to the normalized Gibbs matrix in the original frame. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped MatrixOrder ComplexOrder

theorem clock_box {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α]
    (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian) (θ : ℝ) (hθ : 0 ≤ θ) :
    let γ := thermalDensity β H
    let Q := CFC.sqrt γ
    let J := fun A B : Obs ι => (Aᴴ * (Q * B * Q)).trace
    let E := opExp θ (timeGen β κ hκ H hH S)
    let P := opExp θ (timePreGen β κ hκ H hH S)
    let G := E - LinearMap.id
    let D := P - LinearMap.id
    (∀ ρ A, (P ρ * A).trace = (ρ * E A).trace) ∧ E 1 = 1 ∧ P γ = γ ∧
    (∀ X, P (Q * X * Q) = Q * E X * Q) ∧ (∀ A B, J A (E B) = J (E A) B) ∧
    (∀ ρ A, (D ρ * A).trace = (ρ * G A).trace) ∧ G 1 = 0 ∧ D γ = 0 ∧
    (∀ X, D (Q * X * Q) = Q * G X * Q) ∧ (∀ A B, J A (G B) = J (G A) B) ∧
    ∀ A, (J A (G A)).im = 0 ∧ (J A (G A)).re ≤ 0 := by
  refine ⟨clockUpdate_dual β κ hκ H hH S θ, clockUpdate_one β κ hκ H hH S θ,
    clockPreUpdate_stationary β κ hκ H hH S θ hS, clockPreUpdate_sandwich β κ hκ H hH S θ hS,
    clockUpdate_kms β κ hκ H hH S θ hS, clockDiff_dual β κ hκ H hH S θ,
    clockDiff_one β κ hκ H hH S θ, clockPreDiff_stationary β κ hκ H hH S θ hS,
    clockPreDiff_sandwich β κ hκ H hH S θ hS, clockDiff_kms β κ hκ H hH S θ hS, fun A => ?_⟩
  exact (Complex.nonpos_iff.mp (clockDiff_kms_nonpos β κ hκ H hH S θ hS hθ A)).symm

theorem clock_region {Ω α : Type} [DecidableEq Ω] [Fintype α]
    (Λ : Finset Ω) (x : Ω) (hx : x ∈ Λ) (q : ℕ) [NeZero q]
    (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Y : Finset Ω) → LocalObs Y q) (hΦ : ∀ Y, (Φ Y).IsHermitian)
    (F : α → LocalObs {x} q) (hF : ∀ a, (F a).IsHermitian) (θ : ℝ) (hθ : 0 ≤ θ) :
    let H := boxHamiltonian Λ q Φ
    let hH : H.IsHermitian := boxHamiltonian_hermitian Λ q Φ hΦ
    let S := fun a => regionEmbed (Finset.singleton_subset_iff.mpr hx) q (F a)
    let γ := thermalDensity β H
    let Q := CFC.sqrt γ
    let J := fun A B : LocalObs Λ q => (Aᴴ * (Q * B * Q)).trace
    let E := opExp θ (timeGen β κ hκ H hH S)
    let P := opExp θ (timePreGen β κ hκ H hH S)
    let G := E - LinearMap.id
    let D := P - LinearMap.id
    (∀ ρ A, (P ρ * A).trace = (ρ * E A).trace) ∧ E 1 = 1 ∧ P γ = γ ∧
    (∀ X, P (Q * X * Q) = Q * E X * Q) ∧ (∀ A B, J A (E B) = J (E A) B) ∧
    (∀ ρ A, (D ρ * A).trace = (ρ * G A).trace) ∧ G 1 = 0 ∧ D γ = 0 ∧
    (∀ X, D (Q * X * Q) = Q * G X * Q) ∧ (∀ A B, J A (G B) = J (G A) B) ∧
    ∀ A, (J A (G A)).im = 0 ∧ (J A (G A)).re ≤ 0 := by
  exact clock_box β κ hκ _ (boxHamiltonian_hermitian Λ q Φ hΦ) _
    (boxSite_hermitian hx q F hF) θ hθ

end StationaryStates.Common
