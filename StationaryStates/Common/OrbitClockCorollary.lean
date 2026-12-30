import StationaryStates.Common.OrbitProductInvariant
import StationaryStates.Common.OrbitClockLimits

/-! Clock trajectories under the integrated defect estimate. In the
absence of any a priori uniqueness hypothesis, the limiting states
annihilate all individual Lindblad generators. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 < θ)

    (h0 : Φ ∅ = 0) (hF : ∀ x a, (F x a).IsHermitian)

include hβ hd hq hR hr htr hf hθ h0 hF

variable {P Q : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (hp : QuasiDynamics (lindbladSystem q β κ hκ Φ hΦ F) P)
    (hq' : QuasiDynamics (clockSystem q β κ hκ Φ hΦ F θ) Q)
    (ht : QuasiTranslation Q)

include hp hq' ht

theorem translated_clock_periodic {ν : QuasiLocal d q →L[ℂ] ℂ}
    (hν : QuasiState ν) (hv : QuasiInvariant ν) {e : ℝ}
    (hb : QuasiClockBound (clockSystem q β κ hκ Φ hΦ F θ) Q ν e)
    {u : ℝ} (hu : 0 < u) (h : ∀ B, ν (Q u B) = ν B) :
    QuasiSiteStationary (lindbladSystem q β κ hκ Φ hΦ F) ν ∧
      (∀ t : ℝ, 0 ≤ t → ∀ B, ν (Q t B) = ν B) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ B, ν (P t B) = ν B) :=
  (translated_clock_cluster β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ h0 hF
    hp hq' ht hν hv hb (quasiCluster_periodic hq' hu h)).2.2.2

theorem translated_clock_convergence
    (hb : ∀ ν, QuasiState ν → QuasiInvariant ν →
      ∃ e, QuasiClockBound (clockSystem q β κ hκ Φ hΦ F θ) Q ν e)
    (ω : QuasiLocal d q →L[ℂ] ℂ) :
    let L := lindbladSystem q β κ hκ Φ hΦ F
    (∀ ν, QuasiState ν → QuasiInvariant ν →
      Tendsto (quasiWeakOrbit Q ν) atTop (𝓝 (StrongDual.toWeakDual ω))) ↔
    QuasiState ω ∧ QuasiInvariant ω ∧ QuasiSiteStationary L ω ∧
      ∀ ρ, QuasiState ρ → QuasiInvariant ρ → QuasiSiteStationary L ρ → ρ = ω := by
  intro L
  have hc : ∀ ν, QuasiState ν → QuasiInvariant ν → ∀ ρ, QuasiCluster Q ν ρ →
      QuasiState ρ ∧ QuasiInvariant ρ ∧ QuasiSiteStationary L ρ := by
    intro ν hν hv ρ h
    obtain ⟨_,he⟩ := hb ν hν hv
    obtain ⟨hs,hi,_,hl,_⟩ := translated_clock_cluster β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ
      hθ h0 hF hp hq' ht hν hv he h
    exact ⟨hs,hi,hl⟩
  constructor
  · intro h
    obtain ⟨ν,hν,hv⟩ := quasiState_invariant_exists d q
    obtain ⟨hs,hi,hl⟩ := hc ν hν hv ω (h ν hν hv).mapClusterPt
    refine ⟨hs,hi,hl,fun ρ hρ htr' hstat => ?_⟩
    have hf' := ((translated_site_stationary β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ
      hθ h0 hF ρ).mpr hstat).fixed hq'
    ext A
    have hlim : Tendsto (fun s => ρ (Q s A)) atTop (𝓝 (ω A)) :=
      (quasiWeak_eval A).continuousAt.tendsto.comp (h ρ hρ htr')
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht' => (hf' t ht' A).symm)) hlim
  · rintro ⟨_,_,_,hu⟩ ν hν hv
    apply quasiWeakOrbit_limit hq'
    intro ρ hρ
    obtain ⟨hs,hi,hl⟩ := hc ν hν hv ρ hρ
    exact hu ρ hs hi hl

end StationaryStates.Common
