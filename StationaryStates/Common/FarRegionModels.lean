import StationaryStates.Common.FarClosedRegion

/-! B 3.4 for the two actual models, including the exact commuting cutoff. -/
noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)

include hq hf hθ in
theorem model_regionFar {e : ℕ → ℝ} (he : ∀ i, 0 ≤ e i)
    (hL : quasiSiteLocality (lindbladSystem q β κ hκ Φ hΦ F) e)
    (hC : quasiSiteLocality (clockSystem q β κ hκ Φ hΦ F θ) e) :
    QuasiRegionFar (lindbladSystem q β κ hκ Φ hΦ F) e ∧
    QuasiRegionFar (clockSystem q β κ hκ Φ hΦ F θ) e := by
  obtain ⟨h₁,h₂⟩ := model_quasiFar β κ hκ Φ hΦ F hq hf θ hθ hL hC
  exact ⟨h₁.region he,h₂.region he⟩

include hq hr hf hθ in
theorem commuting_regionFar (hcomm : InteractionCommutes Φ) :
    let M := samplerBound β κ (∑ a, ‖F 0 a‖^2)
    let e := cutoffWeight R M
    QuasiRegionFar (lindbladSystem q β κ hκ Φ hΦ F) e ∧
    QuasiRegionFar (clockSystem q β κ hκ Φ hΦ F θ) e := by
  obtain ⟨_,h0,_,hL,hC⟩ := commuting_quasiLocality β κ hκ Φ hΦ F hq R hr hf θ hθ hcomm
  exact model_regionFar β κ hκ Φ hΦ F hq hf θ hθ h0 hL hC

include hβ hq hR hr htr hf hθ in
theorem translated_regionFar :
    ∃ (e : ℕ → ℝ) (K c : ℝ), 0 < K ∧ 0 < c ∧ Antitone e ∧ (∀ j, 0 ≤ e j) ∧
      (∀ j, e j ≤ K * (1+(j:ℝ))^d * Real.exp (-c*j)) ∧
      Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1) * e j else 0) ∧
      quasiSiteLocality (lindbladSystem q β κ hκ Φ hΦ F) e ∧
      quasiSiteLocality (clockSystem q β κ hκ Φ hΦ F θ) e ∧
      QuasiRegionFar (lindbladSystem q β κ hκ Φ hΦ F) e ∧
      QuasiRegionFar (clockSystem q β κ hκ Φ hΦ F θ) e := by
  obtain ⟨e,K,c,hK,hc,hmono,h0,hdec,hs,hL,hC⟩ :=
    translated_quasiLocality β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ
  exact ⟨e,K,c,hK,hc,hmono,h0,hdec,hs,hL,hC,model_regionFar β κ hκ Φ hΦ F hq hf θ hθ h0 hL hC⟩

end StationaryStates.Common
