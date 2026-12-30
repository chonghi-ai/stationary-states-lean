import StationaryStates.Common.OrbitLayerLoss
import StationaryStates.Common.OrbitFluxNorm
import StationaryStates.Common.OrbitClockRate

/-! B Section 6.2. Both nested entropies are actual entropy productions,
with their nonnegativity on arbitrary finite supports. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hf : SiteTranslates F)
    (hF : ∀ x a, (F x a).IsHermitian) (θ : ℝ) (hθ : 0 ≤ θ)
    {D : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ D)
    (ρ : Density (Config D q)) (hρ : ρ.mat.PosDef)

include hx

omit [NeZero q] in
theorem site_lindblad_self :
    lindbladSystem q β κ hκ Φ hΦ F D D x = timeGen β κ hκ (boxHamiltonian D q Φ)
      (boxHamiltonian_hermitian D q Φ hΦ) (outerSpin F hx) := by
  rw [timeGen_eq_boxGen,lindbladSystem_self β κ hκ Φ hΦ F hx]

omit [NeZero q] in
theorem site_clock_self :
    clockSystem q β κ hκ Φ hΦ F θ D D x = clockDiff β κ hκ (boxHamiltonian D q Φ)
      (boxHamiltonian_hermitian D q Φ hΦ) (outerSpin F hx) θ := by
  rw [clockSystem_valid q β κ hκ Φ hΦ F θ (Finset.Subset.refl D) hx]
  simp only [outerSiteClock,outerSiteGen,regionEmbed_self,clockDiff,clockUpdate]
  rfl

theorem lindblad_nested_eq :
    let H := boxHamiltonian D q Φ
    let hH := boxHamiltonian_hermitian D q Φ hΦ
    let S := outerSpin F hx
    nestedEntropy (lindbladSystem q β κ hκ Φ hΦ F) β Φ D ρ x =
      entropyProduction (timePreGen β κ hκ H hH S) ρ (entropyX ρ.mat (boxGibbs β H hH).mat) := by
  have h1 := (lindbladSystem_structural q β κ hκ Φ hΦ F).2.1
  rw [← finiteSiteEntropy_self _ h1 β Φ hΦ ρ hx,finiteSiteEntropy,
    site_lindblad_self β κ hκ Φ hΦ F hx]
  exact observableRate_dual _ _ (timeGen_dual _ _ _ _ _ _)

theorem clock_nested_eq :
    let H := boxHamiltonian D q Φ
    let hH := boxHamiltonian_hermitian D q Φ hΦ
    let S := outerSpin F hx
    nestedEntropy (clockSystem q β κ hκ Φ hΦ F θ) β Φ D ρ x =
      observableRate (clockDiff β κ hκ H hH S θ) ρ (boxGibbs β H hH) := by
  have h1 := (clockSystem_structural q β κ hκ Φ hΦ F θ).2.1
  rw [← finiteSiteEntropy_self _ h1 β Φ hΦ ρ hx,finiteSiteEntropy,
    site_clock_self β κ hκ Φ hΦ F θ hx]

include hβ hF hρ

theorem lindblad_nested_nonneg :
    0 ≤ nestedEntropy (lindbladSystem q β κ hκ Φ hΦ F) β Φ D ρ x := by
  rw [lindblad_nested_eq β κ hκ Φ hΦ F hx ρ]
  exact timeEntropy_nonneg β κ hβ hκ _ _ _ (fun a => regionEmbed_hermitian _ q _ (hF x a)) ρ hρ

include hθ in
theorem clock_nested_nonneg :
    0 ≤ nestedEntropy (clockSystem q β κ hκ Φ hΦ F θ) β Φ D ρ x := by
  rw [← finiteSiteEntropy_self _ (clockSystem_structural q β κ hκ Φ hΦ F θ).2.1 β Φ hΦ ρ hx]
  exact (clock_trace_sq β κ hβ hκ Φ hΦ F hF θ hθ hx ρ hρ).1

end StationaryStates.Common
