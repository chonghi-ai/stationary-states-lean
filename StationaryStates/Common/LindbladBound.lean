import StationaryStates.Common.BoundTime
import StationaryStates.Common.OuterSquare
import StationaryStates.Common.ClockBound
import StationaryStates.Common.SiteTranslation

/-! Evaluate the generator bound directly on Y using D's Hamiltonian.
No estimate on the norm of an amplification of a general linear map is used. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem outerSiteGen_opNorm_le {Ω α : Type} [DecidableEq Ω] [Fintype α]
    {D Y : Finset Ω} {x : Ω} (h : D ⊆ Y) (hx : x ∈ D) (q : ℕ) (hq : 1 ≤ q)
    (β κ : ℝ) (hκ : 0 < κ) (Φ : (Z : Finset Ω) → LocalObs Z q)
    (hΦ : ∀ Z, (Φ Z).IsHermitian) (F : α → LocalObs {x} q) (s₀ : ℝ)
    (hs : ∑ a, ‖F a‖ ^ 2 ≤ s₀) :
    ‖(outerSiteGen h hx q β κ hκ Φ hΦ F).toContinuousLinearMap‖ ≤
      (1 + 2 * kernelMass (kKernel β)) * jumpBudget β κ s₀ := by
  let H := boxHamiltonian D q Φ
  let S := fun a => regionEmbed (Finset.singleton_subset_iff.mpr hx) q (F a)
  have hH := boxHamiltonian_hermitian D q Φ hΦ
  exact timeGen_opNorm_le β κ hκ (regionEmbed h q H) (regionEmbed_hermitian h q H hH)
    (fun a => regionEmbed h q (S a)) s₀ ((embedded_site_square h hx hq F).trans_le hs)

variable {d : ℕ} {α : Type} [Fintype α] (q : ℕ) (hq : 1 ≤ q) (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)
include hq

theorem lindbladSystem_bound (s₀ : ℝ) (hs : SiteSquareBound F s₀) :
    SystemBound (lindbladSystem q β κ hκ Φ hΦ F) (samplerBound β κ s₀) := by
  intro Y D h x hx
  rw [lindbladSystem_valid _ _ _ _ _ _ _ h hx]
  exact (outerSiteGen_opNorm_le h hx q hq β κ hκ Φ hΦ (F x) s₀ (hs x)).trans
    (le_max_left _ _)

theorem translated_system_bounds (ht : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ) :
    let s₀ := ∑ a, ‖F 0 a‖ ^ 2
    let M₀ := samplerBound β κ s₀
    SystemBound (lindbladSystem q β κ hκ Φ hΦ F) M₀ ∧
      SystemBound (clockSystem q β κ hκ Φ hΦ F θ) M₀ :=
  ⟨lindbladSystem_bound q hq β κ hκ Φ hΦ F _ ht.squareBound,
    clockSystem_bound q β κ hκ Φ hΦ F θ hθ _⟩

end StationaryStates.Common
