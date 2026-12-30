import StationaryStates.Common.OrbitIntegrated
import StationaryStates.Common.OrbitClockApprox
import StationaryStates.Common.OrbitLindbladApprox

/-! A Proposition 9.1 for both actual samplers with the specified
constant, for every translation-invariant initial state. -/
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
    {P Q : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (hp : QuasiDynamics (lindbladSystem q β κ hκ Φ hΦ F) P)
    (ht : QuasiTranslation P)
    (hw : QuasiDynamics (clockSystem q β κ hκ Φ hΦ F θ) Q)
    (ht' : QuasiTranslation Q)
    {ν : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiState ν) (hv : QuasiInvariant ν)

include hβ hF hd hq hR hr htr hf hν hv

include hp ht in
theorem translated_lindblad_bound :
    QuasiLindbladBound β κ Φ F P ν (gibbsVolumeRate q β (originInteractionNorm Φ)) := by
  obtain ⟨e,K,c,hK,hc,_,he,hb,_,hl,_⟩ := translated_finiteRange_locality
    β κ hκ Φ hΦ F hβ hq R hR hr htr hf 0 le_rfl
  have lb := (translated_system_bounds q hq β κ hκ Φ hΦ F hf 0 le_rfl).1
  obtain ⟨hs,h1,hcomp⟩ := lindbladSystem_structural q β κ hκ Φ hΦ F
  intro a r Y A
  exact FiniteRateTest.bound hcomp lb hl hs h1 he (lindbladSystem_gk q β κ hκ Φ hΦ F)
    hq hd (samplerBound_ge_two _ _ _) K c hK hc hb hp ht hν hv β hβ.le Φ hΦ R hr htr
    (lindblad_dissipation β κ hβ hκ Φ hΦ F hF)
    (lindblad_rate_test β κ hβ hκ Φ hΦ F hq R hR hr htr hf hF a r Y A)

include hw ht' hθ in
theorem translated_clock_bound :
    QuasiClockBound (clockSystem q β κ hκ Φ hΦ F θ) Q ν
      (gibbsVolumeRate q β (originInteractionNorm Φ)) := by
  obtain ⟨e,K,c,hK,hc,_,he,hb,_,_,hl⟩ := translated_finiteRange_locality
    β κ hκ Φ hΦ F hβ hq R hR hr htr hf θ hθ
  have lb := (translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ).2
  obtain ⟨hs,h1,hcomp⟩ := clockSystem_structural q β κ hκ Φ hΦ F θ
  intro Y A
  exact FiniteRateTest.bound hcomp lb hl hs h1 he (clockSystem_gk q β κ hκ Φ hΦ F θ hθ)
    hq hd (samplerBound_ge_two _ _ _) K c hK hc hb hw ht' hν hv β hβ.le Φ hΦ R hr htr
    (clock_dissipation β κ hβ hκ Φ hΦ F hF θ hθ)
    (clock_rate_test β κ hβ hκ Φ hΦ F hq htr hf hF θ hθ hw Y A)

end StationaryStates.Common
