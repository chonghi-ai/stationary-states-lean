import StationaryStates.Common.OrbitRestriction
import StationaryStates.Common.OrbitEntropyBound
import StationaryStates.Common.OrbitStepCount

/-! A Section 6, Step 1. The Gibbs smoothing and the single-site
predual estimate are for the actual balls centered at the tested site. -/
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
    {ν : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiState ν)
    (hstat : QuasiSiteStationary (lindbladSystem q β κ hκ Φ hΦ F) ν)
    {x : Fin d → ℤ} {D : Finset (Fin d → ℤ)} (hx : x ∈ D)


theorem ball_center (x : Fin d → ℤ) (n : ℕ) : x ∈ latticeBall n x :=
  (mem_latticeBall n x x).mpr (by simp)

def regularizedRestriction (h : QuasiState ν) (Y : Finset (Fin d → ℤ)) :
    Density (Config Y q) :=
  volumeMix (h.density Y) (boxGibbs β (boxHamiltonian Y q Φ)
    (boxHamiltonian_hermitian Y q Φ hΦ)) Y.card

def ballEntropy (h : QuasiState ν) (y : Fin d → ℤ) (n : ℕ) : ℝ :=
  boxEntropyProduction β κ (boxHamiltonian (latticeBall n y) q Φ)
    (boxHamiltonian_hermitian (latticeBall n y) q Φ hΦ)
    (outerSpin F (ball_center y n)) (regularizedRestriction β Φ hΦ h (latticeBall n y))

include hβ hq hr htr hf hF hstat

theorem regularizedRestriction_estimate {ε : ℝ}
    (hl : ‖siteLimit (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) x -
      quasiSite (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) D x‖ ≤ ε) :
    let σ := regularizedRestriction β Φ hΦ hν D
    σ.mat.PosDef ∧
    |boxEntropyProduction β κ (boxHamiltonian D q Φ)
      (boxHamiltonian_hermitian D q Φ hΦ) (outerSpin F hx) σ| ≤
        ε * ((1 + gibbsVolumeRate q β (originInteractionNorm Φ)) * D.card) := by
  have hγ := gibbsLocal_marginal β hβ.le Φ hΦ (originInteractionNorm_strength Φ hr htr)
    (Finset.Subset.refl D)
  rw [restrictState_self] at hγ
  exact volumeMix_entropy β κ hβ.le _ _ (outerSpin F hx)
    (fun a => regionEmbed_hermitian _ q _ (hF x a)) (hν.density D)
    (originInteractionNorm_nonneg Φ) ((norm_nonneg _).trans hl) hγ
    (restriction_lindblad_test β κ hκ Φ hΦ F hq hf hν hstat hx hl)

include hR in
theorem ballEntropy_bounds (x : Fin d → ℤ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      let Y := latticeBall n x
      (regularizedRestriction β Φ hΦ hν Y).mat.PosDef ∧
      matrixTraceNorm (boxPreGen β κ (boxHamiltonian Y q Φ)
        (boxHamiltonian_hermitian Y q Φ hΦ) (outerSpin F (ball_center x n))
        (hν.density Y).mat) ≤ decayProfile d C c n ∧
      |ballEntropy β κ Φ hΦ F hν x n| ≤ decayProfile d C c n *
        ((1 + gibbsVolumeRate q β (originInteractionNorm Φ)) * Y.card) := by
  obtain ⟨C,c,hC,hc,hl,_⟩ := translated_boundary β κ hβ hκ Φ hΦ F hq R hR hr htr hf 0 le_rfl
  refine ⟨C,c,hC,hc,fun n hn => ?_⟩
  have h := hl.2.2 _ x (ball_center x n) n hn (fun z hz =>
    (not_le.mp (mt (mem_latticeBall n x z).mpr hz)).le)
  have hp := regularizedRestriction_estimate β κ hβ hκ Φ hΦ F hq R hr htr hf hF hν hstat
    (ball_center x n) h
  exact ⟨hp.1,restriction_lindblad_predual β κ hκ Φ hΦ F hq hf hν hstat (ball_center x n) h,hp.2⟩

end StationaryStates.Common
