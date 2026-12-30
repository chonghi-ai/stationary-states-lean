import StationaryStates.Common.TimeBalance
import StationaryStates.Common.BoxHamiltonian

/-! A Lemma 3.1 in matrix coordinates and on an arbitrary finite region containing x. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder

/-- Every pairing and the Gibbs normalization are displayed in the original frame. -/
theorem lemma31 {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α]
    (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian) :
    let T := NormedSpace.exp ((-(β : ℂ)) • H)
    let γ := T.trace⁻¹ • T
    let Q := CFC.sqrt γ
    let J := fun A B : Obs ι => (Aᴴ * (Q * B * Q)).trace
    let L := timeGen β κ hκ H hH S
    let P := timePreGen β κ hκ H hH S
    T.trace ≠ 0 ∧ γ.trace = 1 ∧ γ.PosDef ∧
    (∀ ρ A, (P ρ * A).trace = (ρ * L A).trace) ∧ L 1 = 0 ∧
    (∀ X, P (Q * X * Q) = Q * L X * Q) ∧ P γ = 0 ∧
    (∃ p : InnerProductSpace.Core ℂ (Obs ι), ∀ A B, p.inner A B = J A B) ∧
    (∀ A B, J A (L B) = J (L A) B) ∧
    ∀ A, (J A (L A)).im = 0 ∧ (J A (L A)).re ≤ 0 := by
  refine ⟨thermalTrace_ne_zero β H hH, (boxGibbs β H hH).normalized, boxGibbs_faithful β H hH,
    timeGen_dual β κ hκ H hH S, timeGen_one β κ hκ H hH S,
    timePreGen_sandwich β κ hκ H hH S hS, timePreGen_stationary β κ hκ H hH S hS,
    boxKMS_inner β H hH, timeGen_kms β κ hκ H hH S hS, fun A => ?_⟩
  exact (Complex.nonpos_iff.mp (timeGen_kms_nonpos β κ hκ H hH S hS A)).symm

/-- The actual embedded site inputs and the sum over all subsets of the finite box. -/
theorem lemma31_region {Ω α : Type} [DecidableEq Ω] [Fintype α]
    (Λ : Finset Ω) (x : Ω) (hx : x ∈ Λ) (q : ℕ) [NeZero q]
    (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Y : Finset Ω) → LocalObs Y q) (hΦ : ∀ Y, (Φ Y).IsHermitian)
    (F : α → LocalObs {x} q) (hF : ∀ a, (F a).IsHermitian) :
    let H := boxHamiltonian Λ q Φ
    let hH : H.IsHermitian := boxHamiltonian_hermitian Λ q Φ hΦ
    let S := fun a => regionEmbed (Finset.singleton_subset_iff.mpr hx) q (F a)
    let T := NormedSpace.exp ((-(β : ℂ)) • H)
    let γ := T.trace⁻¹ • T
    let Q := CFC.sqrt γ
    let J := fun A B : LocalObs Λ q => (Aᴴ * (Q * B * Q)).trace
    let L := timeGen β κ hκ H hH S
    let P := timePreGen β κ hκ H hH S
    T.trace ≠ 0 ∧ γ.trace = 1 ∧ γ.PosDef ∧
    (∀ ρ A, (P ρ * A).trace = (ρ * L A).trace) ∧ L 1 = 0 ∧
    (∀ X, P (Q * X * Q) = Q * L X * Q) ∧ P γ = 0 ∧
    (∃ p : InnerProductSpace.Core ℂ (LocalObs Λ q), ∀ A B, p.inner A B = J A B) ∧
    (∀ A B, J A (L B) = J (L A) B) ∧
    ∀ A, (J A (L A)).im = 0 ∧ (J A (L A)).re ≤ 0 := by
  exact lemma31 β κ hκ _ (boxHamiltonian_hermitian Λ q Φ hΦ) _
    (boxSite_hermitian hx q F hF)

end StationaryStates.Common
