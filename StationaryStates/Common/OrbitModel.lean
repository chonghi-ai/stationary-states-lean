import StationaryStates.Common.OrbitDynamics

/-! A Proposition 2.4 for both samplers, with only the translated model
data as arguments. The site generators here are the norm limits of the
original finite-region sampler maps. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)

include hβ hd hq hR hr htr hf hθ

set_option maxHeartbeats 1000000 in
theorem translated_dynamics :
    ∃ P Q : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q,
      QuasiDynamics (lindbladSystem q β κ hκ Φ hΦ F) P ∧
      QuasiDynamics (clockSystem q β κ hκ Φ hΦ F θ) Q := by
  obtain ⟨e,K,c,hK,hc,_,he,hb,_,hl,hw⟩ := translated_finiteRange_locality
    β κ hκ Φ hΦ F hβ hq R hR hr htr hf θ hθ
  obtain ⟨lb,cb⟩ := translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ
  obtain ⟨ls,l1,lc⟩ := lindbladSystem_structural q β κ hκ Φ hΦ F
  obtain ⟨cs,c1,cc⟩ := clockSystem_structural q β κ hκ Φ hΦ F θ
  have hoL : OrbitCauchy (lindbladSystem q β κ hκ Φ hΦ F) := lindblad_orbit_cauchy hd hq β κ _ hβ R hR _ hκ Φ hΦ hr
    (siteStrength_translate Φ hr htr.norm_eq) F hf.squareBound
  have hoC : OrbitCauchy (clockSystem q β κ hκ Φ hΦ F θ) := clock_orbit_cauchy hd hq β κ _ hβ R hR _ hκ Φ hΦ hr
    (siteStrength_translate Φ hr htr.norm_eq) F hf.squareBound θ hθ
  have hgL := lindbladSystem_gk q β κ hκ Φ hΦ F
  have hgC := clockSystem_gk q β κ hκ Φ hΦ F θ hθ
  exact ⟨_, _, quasiDynamics_of_system lc lb hl ls l1 he hoL hgL hq hd (samplerBound_ge_two _ _ _)
    K c hK hc hb, quasiDynamics_of_system cc cb hw cs c1 he hoC hgC hq hd
    (samplerBound_ge_two _ _ _) K c hK hc hb⟩

end StationaryStates.Common
