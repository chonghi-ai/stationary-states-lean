import StationaryStates.Common.OrbitClockLimits
import StationaryStates.Common.OrbitLindbladTests

/-! Limit points of the finite-range semigroups under Proposition 9.1.
The parameter e in the quantitative input may in particular be chosen to
be log q + 2βS for the site-strength bound S. -/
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

set_option maxHeartbeats 1600000 in
theorem translated_test_limits :
    let L := lindbladSystem q β κ hκ Φ hΦ F
    let C := clockSystem q β κ hκ Φ hΦ F θ
    ∃ P Q : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q,
      (QuasiDynamics L P ∧ QuasiUnique L P ∧ QuasiTranslation P) ∧
      (QuasiDynamics C Q ∧ QuasiUnique C Q ∧ QuasiTranslation Q) ∧
      (∀ ν : QuasiLocal d q →L[ℂ] ℂ, QuasiState ν → QuasiInvariant ν →
        (∃ ω, QuasiCluster P ν ω) ∧ (∃ ω, QuasiCluster Q ν ω) ∧
        (∀ e, QuasiLindbladBound β κ Φ F P ν e →
          ∀ ω, QuasiCluster P ν ω → QuasiState ω ∧ QuasiInvariant ω ∧
            QuasiHalfShift β κ Φ F ω) ∧
        (∀ e, QuasiClockBound C Q ν e →
          ∀ ω, QuasiCluster Q ν ω → QuasiState ω ∧ QuasiInvariant ω ∧
            QuasiSiteStationary C ω ∧ QuasiSiteStationary L ω ∧
            (∀ s : ℝ, 0 ≤ s → ∀ B, ω (Q s B) = ω B) ∧
            (∀ s : ℝ, 0 ≤ s → ∀ B, ω (P s B) = ω B))) := by
  intro L C
  obtain ⟨P,Q,hp,hq'⟩ := translated_dynamics_unique β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ.le
  refine ⟨P,Q,hp,hq',fun ν hν hv => ⟨quasiCluster_exists hp.1 ν,
    quasiCluster_exists hq'.1 ν,?_,?_⟩⟩
  · intro e hb ω h
    exact ⟨h.state hp.1 hν,h.invariant hp.2.2 hv,
      h.half_shift β κ hκ Φ hΦ F hq R hR hr htr hf hp.1 hp.2.2 hv hb⟩
  · intro e hb ω h
    exact translated_clock_cluster β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ h0 hF
      hp.1 hq'.1 hq'.2.2 hν hv hb h

end StationaryStates.Common
