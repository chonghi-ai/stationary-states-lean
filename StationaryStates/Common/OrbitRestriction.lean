import StationaryStates.Common.OrbitPredualNorm
import StationaryStates.Common.OrbitDensity
import StationaryStates.Common.OrbitClockTests
import StationaryStates.Common.QuasiBoundary

/-! Restrict a state annihilating each site to a finite volume. The
predual error is bounded by the same locality error in trace norm. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F)

    (hF : ∀ x a, (F x a).IsHermitian)
    {ν : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiState ν)
    (hstat : QuasiSiteStationary (lindbladSystem q β κ hκ Φ hΦ F) ν)
    {x : Fin d → ℤ} {D : Finset (Fin d → ℤ)} (hx : x ∈ D)


omit [NeZero q] in
theorem lindbladSystem_self :
    lindbladSystem q β κ hκ Φ hΦ F D D x = boxGen β κ (boxHamiltonian D q Φ)
      (boxHamiltonian_hermitian D q Φ hΦ) (outerSpin F hx) := by
  rw [system_expanded β κ hκ Φ hΦ F (Finset.Subset.refl D) hx,timeGen_eq_boxGen]
  simp only [outerHam,regionEmbed_self]

include hq hf hstat

theorem restriction_lindblad_test {ε : ℝ}
    (hl : ‖siteLimit (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) x -
      quasiSite (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) D x‖ ≤ ε)
    (B : LocalObs D q) :
    ‖((hν.density D).mat * boxGen β κ (boxHamiltonian D q Φ)
      (boxHamiltonian_hermitian D q Φ hΦ) (outerSpin F hx) B).trace‖ ≤ ε * ‖B‖ := by
  let ι := quasiInclusion d q
  let T := lindbladSystem q β κ hκ Φ hΦ F
  have hc := (lindbladSystem_structural q β κ hκ Φ hΦ F).2.2
  have hb := (translated_system_bounds q hq β κ hκ Φ hΦ F hf 0 le_rfl).1
  have hw := (hν.apply_le ((siteLimit ι T x - quasiSite ι T D x) (regionToAmbient ι D B))).trans
    (ContinuousLinearMap.le_of_opNorm_le _ hl _)
  rw [ContinuousLinearMap.sub_apply, map_sub, hstat, zero_sub, norm_neg,
    quasiSite_region ι quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
      T hc hb hx (Finset.Subset.refl D), regionToAmbient_norm ι quasiInclusion_norm hq] at hw
  rw [hν.density_pair,← lindbladSystem_self β κ hκ Φ hΦ F hx]
  exact hw

theorem restriction_lindblad_predual {ε : ℝ}
    (hl : ‖siteLimit (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) x -
      quasiSite (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) D x‖ ≤ ε) :
    matrixTraceNorm (boxPreGen β κ (boxHamiltonian D q Φ)
      (boxHamiltonian_hermitian D q Φ hΦ) (outerSpin F hx) (hν.density D).mat) ≤ ε := by
  apply GKForm.predual_bound _ (boxGen_dual β κ _ _ _) _ ((norm_nonneg _).trans hl)
  · exact restriction_lindblad_test β κ hκ Φ hΦ F hq hf hν hstat hx hl
  · rw [← lindbladSystem_self β κ hκ Φ hΦ F hx]
    exact lindbladSystem_gk q β κ hκ Φ hΦ F D D x

end StationaryStates.Common
