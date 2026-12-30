import StationaryStates.Common.OrbitClockTests
import StationaryStates.Common.StepDecay
import StationaryStates.Common.OrbitCovariantModel

/-! A clock trajectory with the square bound has limit points stationary
under both samplers. The single-update equivalence here is the proved
finite-range result. -/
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

theorem translated_site_stationary (ω : QuasiLocal d q →L[ℂ] ℂ) :
    QuasiSiteStationary (clockSystem q β κ hκ Φ hΦ F θ) ω ↔
      QuasiSiteStationary (lindbladSystem q β κ hκ Φ hΦ F) ω :=
  forall_congr' fun x =>
    translated_clock_kernel β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ h0 hF x ω hθ

variable {P Q : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ}

theorem translated_clock_cluster
    (hp : QuasiDynamics (lindbladSystem q β κ hκ Φ hΦ F) P)
    (hq' : QuasiDynamics (clockSystem q β κ hκ Φ hΦ F θ) Q)
    (ht : QuasiTranslation Q) (hν : QuasiState ν) (hv : QuasiInvariant ν)
    {e : ℝ} (hb : QuasiClockBound (clockSystem q β κ hκ Φ hΦ F θ) Q ν e)
    (h : QuasiCluster Q ν ω) :
    QuasiState ω ∧ QuasiInvariant ω ∧
    QuasiSiteStationary (clockSystem q β κ hκ Φ hΦ F θ) ω ∧
    QuasiSiteStationary (lindbladSystem q β κ hκ Φ hΦ F) ω ∧
    (∀ s : ℝ, 0 ≤ s → ∀ B, ω (Q s B) = ω B) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ B, ω (P s B) = ω B) := by
  obtain ⟨f,K,c,hK,hc,_,hf0,hb',_,_,hw⟩ := translated_finiteRange_locality
    β κ hκ Φ hΦ F hβ hq R hR hr htr hf θ hθ.le
  have hlim := siteWeight_tendsto d f hf0 (decay_moment d K c hK hc f hf0 hb')
  have hm := (translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ.le).2
  have hcomp := (clockSystem_structural q β κ hκ Φ hΦ F θ).2.2
  have hs := clockSystem_shift β κ hκ Φ hΦ F htr hf θ
  have hC := h.clock_site hq' ht hv hcomp hm hw hlim hs hb
  have hL := (translated_site_stationary β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ h0 hF ω).mp hC
  exact ⟨h.state hq' hν,h.invariant ht hv,hC,hL,hC.fixed hq',hL.fixed hp⟩

end StationaryStates.Common
