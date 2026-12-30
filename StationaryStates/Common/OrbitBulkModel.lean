import StationaryStates.Common.OrbitBulk

/-! A shared bulk-error sequence for the two actual translated samplers. -/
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

set_option maxHeartbeats 800000 in
theorem translated_bulk (t₀ : ℝ) (ht : 1 ≤ t₀) :
    let M := samplerBound β κ (∑ a, ‖F 0 a‖^2)
    ∃ (e : ℕ → ℝ) (K c : ℝ), 0 < K ∧ 0 < c ∧ Antitone e ∧ (∀ j, 0 ≤ e j) ∧
      (∀ j, e j ≤ K * (1+(j:ℝ))^d * Real.exp (-c*j)) ∧
      QuasiBulk (lindbladSystem q β κ hκ Φ hΦ F) t₀ (bulkDelta d M t₀ e) ∧
      QuasiBulk (clockSystem q β κ hκ Φ hΦ F θ) t₀ (bulkDelta d M t₀ e) := by
  intro M
  obtain ⟨e,K,c,hK,hc,hm,he,hb,_,hl,hw⟩ := translated_finiteRange_locality
    β κ hκ Φ hΦ F hβ hq R hR hr htr hf θ hθ
  obtain ⟨lb,cb⟩ := translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ
  obtain ⟨ls,l1,lc⟩ := lindbladSystem_structural q β κ hκ Φ hΦ F
  obtain ⟨cs,c1,cc⟩ := clockSystem_structural q β κ hκ Φ hΦ F θ
  have hM := samplerBound_ge_two β κ (∑ a, ‖F 0 a‖^2)
  exact ⟨e,K,c,hK,hc,hm,he,hb,
    quasiBulk_of_system lc lb hl ls l1 he (lindbladSystem_gk q β κ hκ Φ hΦ F)
      hq hd hM K c hK hc hb t₀ ht,
    quasiBulk_of_system cc cb hw cs c1 he (clockSystem_gk q β κ hκ Φ hΦ F θ hθ)
      hq hd hM K c hK hc hb t₀ ht⟩

end StationaryStates.Common
