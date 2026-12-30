import StationaryStates.Common.LindbladTotal
import StationaryStates.Common.ClockTotal

/-! A L888–898 and B L513–520, L1833–1837. Only the selected sites vary.
The Hamiltonian, Gibbs matrix and all test matrices live in the full algebra of Λ. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped MatrixOrder ComplexOrder

variable {Ω : Type} [DecidableEq Ω] {Λ I : Finset Ω} (hI : I ⊆ Λ) (q : ℕ) [NeZero q]
variable (β κ : ℝ) (hκ : 0 < κ)
variable (Φ : (Y : Finset Ω) → LocalObs Y q) (hΦ : ∀ Y, (Φ Y).IsHermitian)
variable {α : ↥I → Type} [∀ x, Fintype (α x)]
variable (F : (x : ↥I) → α x → LocalObs {x.val} q) (hF : ∀ x a, (F x a).IsHermitian)
include hF

theorem lindbladSum_region (s : ℝ) :
    let H := boxHamiltonian Λ q Φ
    let hH : H.IsHermitian := boxHamiltonian_hermitian Λ q Φ hΦ
    let γ := thermalDensity β H
    let Q := CFC.sqrt γ
    let J := fun A B : LocalObs Λ q => (Aᴴ * (Q * B * Q)).trace
    let M := lindbladSum hI q β κ hκ H hH F
    let P := lindbladPreSum hI q β κ hκ H hH F
    let T := opExp s M
    let U := opExp s P
    (∀ ρ A, (P ρ * A).trace = (ρ * M A).trace) ∧ M 1 = 0 ∧ P γ = 0 ∧
    (∀ X, P (Q * X * Q) = Q * M X * Q) ∧ (∀ A B, J A (M B) = J (M A) B) ∧
    (∀ A, (J A (M A)).im = 0 ∧ (J A (M A)).re ≤ 0) ∧
    (∀ ρ A, (U ρ * A).trace = (ρ * T A).trace) ∧ T 1 = 1 ∧ U γ = γ ∧
    ∀ A, (γ * T A).trace = (γ * A).trace := by
  intro H hH γ Q J M P T U
  refine ⟨lindbladSum_dual hI q β κ hκ H hH F, lindbladSum_one hI q β κ hκ H hH F,
    lindbladPreSum_stationary hI q β κ hκ H hH F hF, lindbladPreSum_sandwich hI q β κ hκ H hH F hF,
    lindbladSum_kms hI q β κ hκ H hH F hF, fun A => ?_, lindbladSum_flow hI q β κ hκ H hH F hF s⟩
  exact (Complex.nonpos_iff.mp (lindbladSum_kms_nonpos hI q β κ hκ H hH F hF A)).symm

theorem clockSum_region (θ : ℝ) (hθ : 0 ≤ θ) (s : ℝ) :
    let H := boxHamiltonian Λ q Φ
    let hH : H.IsHermitian := boxHamiltonian_hermitian Λ q Φ hΦ
    let γ := thermalDensity β H
    let Q := CFC.sqrt γ
    let J := fun A B : LocalObs Λ q => (Aᴴ * (Q * B * Q)).trace
    let M := clockSum hI q β κ hκ H hH F θ
    let P := clockPreSum hI q β κ hκ H hH F θ
    let T := opExp s M
    let U := opExp s P
    (∀ ρ A, (P ρ * A).trace = (ρ * M A).trace) ∧ M 1 = 0 ∧ P γ = 0 ∧
    (∀ X, P (Q * X * Q) = Q * M X * Q) ∧ (∀ A B, J A (M B) = J (M A) B) ∧
    (∀ A, (J A (M A)).im = 0 ∧ (J A (M A)).re ≤ 0) ∧
    (∀ ρ A, (U ρ * A).trace = (ρ * T A).trace) ∧ T 1 = 1 ∧ U γ = γ ∧
    ∀ A, (γ * T A).trace = (γ * A).trace := by
  intro H hH γ Q J M P T U
  refine ⟨clockSum_dual hI q β κ hκ H hH F θ, clockSum_one hI q β κ hκ H hH F θ,
    clockPreSum_stationary hI q β κ hκ H hH F θ hF, clockPreSum_sandwich hI q β κ hκ H hH F θ hF,
    clockSum_kms hI q β κ hκ H hH F θ hF, fun A => ?_, clockSum_flow hI q β κ hκ H hH F θ hF s⟩
  exact (Complex.nonpos_iff.mp (clockSum_kms_nonpos hI q β κ hκ H hH F θ hF hθ A)).symm

end StationaryStates.Common
