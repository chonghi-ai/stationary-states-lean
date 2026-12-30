import StationaryStates.Common.OrbitUpdateCost
import StationaryStates.Common.OrbitLindbladRate

/-! The actual finite clock observable is a Lindblad exponential
minus the identity. The dissipation and trace bounds hold even at zero
clock length. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F)

    (hF : ∀ x a, (F x a).IsHermitian)
    (θ : ℝ) (hθ : 0 ≤ θ)

include hθ hβ hF

theorem clock_trace_sq {Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ Y)
    (σ : Density (Config Y q)) (hσ : σ.mat.PosDef) :
    let γ := boxGibbs β (boxHamiltonian Y q Φ) (boxHamiltonian_hermitian Y q Φ hΦ)
    let J := clockSystem q β κ hκ Φ hΦ F θ Y Y x
    0 ≤ observableRate J σ γ ∧
      ∀ B : LocalObs Y q, ‖(σ.mat * J B).trace‖^2 ≤
        (Real.sqrt 2 * ‖B‖)^2 * observableRate J σ γ := by
  intro γ J
  let H := boxHamiltonian Y q Φ
  let hH := boxHamiltonian_hermitian Y q Φ hΦ
  let S := outerSpin F hx
  have hs : ∀ a, (S a).IsHermitian := fun a => regionEmbed_hermitian _ q _ (hF x a)
  have he : J = clockDiff β κ hκ H hH S θ := by
    rw [show J = _ from clockSystem_valid q β κ hκ Φ hΦ F θ (Finset.Subset.refl Y) hx]
    simp only [outerSiteClock,outerSiteGen,regionEmbed_self,clockDiff,clockUpdate]
    rfl
  rw [he]
  refine update_trace_sq (timeGen_dual β κ hκ H hH S) (timeGen_gk β κ hκ H hH S)
    σ γ hσ (boxGibbs_faithful _ _ _) (timePreGen_stationary _ _ _ _ _ _ hs) ?_ hθ
  intro ρ hρ
  rw [observableRate_dual ρ γ (timeGen_dual _ _ _ _ _ _)]
  exact timeEntropy_nonneg β κ hβ hκ H hH S hs ρ hρ

theorem clock_dissipation :
    BoxDissipation (clockSystem q β κ hκ Φ hΦ F θ) (gibbsBoxes β Φ hΦ) := by
  intro n Y x hx
  refine ⟨?_,fun σ hσ => (clock_trace_sq β κ hβ hκ Φ hΦ F hF θ hθ hx σ hσ).1⟩
  let H := boxHamiltonian Y q Φ
  let hH := boxHamiltonian_hermitian Y q Φ hΦ
  let S := outerSpin F hx
  have hs : ∀ a, (S a).IsHermitian := fun a => regionEmbed_hermitian _ q _ (hF x a)
  refine ⟨clockPreDiff β κ hκ H hH S θ,?_,clockPreDiff_stationary _ _ _ _ _ _ _ hs⟩
  rw [clockSystem_valid q β κ hκ Φ hΦ F θ (Finset.Subset.refl Y) hx]
  simp only [outerSiteClock,outerSiteGen,regionEmbed_self]
  exact clockDiff_dual β κ hκ H hH S θ

end StationaryStates.Common
