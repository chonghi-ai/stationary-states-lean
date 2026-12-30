import StationaryStates.Common.OrbitSymmetry
import StationaryStates.Common.OrbitModel

/-! Actual translation-covariant samplers. The second conclusion is about
all continuous linear functionals invariant under translations. -/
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

set_option maxHeartbeats 1600000 in
theorem translated_dynamics_unique :
    let L := lindbladSystem q β κ hκ Φ hΦ F
    let C := clockSystem q β κ hκ Φ hΦ F θ
    ∃ P Q : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q,
      (QuasiDynamics L P ∧ QuasiUnique L P ∧ QuasiTranslation P) ∧
      (QuasiDynamics C Q ∧ QuasiUnique C Q ∧ QuasiTranslation Q) := by
  intro L C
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
  have hM := samplerBound_ge_two β κ (∑ a, ‖F 0 a‖^2)
  have hSL := lindbladSystem_shift β κ hκ Φ hΦ F htr hf
  have hSC := clockSystem_shift β κ hκ Φ hΦ F htr hf θ
  exact ⟨_, _,
    ⟨quasiDynamics_of_system lc lb hl ls l1 he hoL hgL hq hd hM K c hK hc hb,
      quasiUnique_of_system lc lb hl ls l1 he hoL hgL hq hd hM K c hK hc hb,
      quasiTranslation_of_system lc lb hl ls l1 he hoL hgL hq hd hM K c hK hc hb hSL⟩,
    ⟨quasiDynamics_of_system cc cb hw cs c1 he hoC hgC hq hd hM K c hK hc hb,
      quasiUnique_of_system cc cb hw cs c1 he hoC hgC hq hd hM K c hK hc hb,
      quasiTranslation_of_system cc cb hw cs c1 he hoC hgC hq hd hM K c hK hc hb hSC⟩⟩

end StationaryStates.Common
