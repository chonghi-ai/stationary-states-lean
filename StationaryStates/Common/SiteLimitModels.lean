import StationaryStates.Common.SiteLimitInterior
import StationaryStates.Common.QuasiInclusion

/-! B Lemma 3.3 for the actual quasi-local algebra and the single-site norm limits. -/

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

def quasiSiteLocality (T : FiniteSystem d q) (e : ℕ → ℝ) : Prop :=
  let I := quasiInclusion d q
  (∀ x, Tendsto (fun D => quasiSite I T D x) atTop (𝓝 (siteLimit I T x))) ∧
  (∀ D D' : Finset (Fin d → ℤ), D ⊆ D' → ∀ x ∈ D, ∀ i : ℕ, 1 ≤ i →
    (∀ z ∈ D' \ D, (i : ℝ) ≤ dist z x) →
    ‖quasiSite I T D' x - quasiSite I T D x‖ ≤ e i) ∧
  (∀ D : Finset (Fin d → ℤ), ∀ x ∈ D, ∀ i : ℕ, 1 ≤ i →
    (∀ z ∉ D, (i : ℝ) ≤ dist z x) →
    ‖siteLimit I T x - quasiSite I T D x‖ ≤ e i)

theorem quasiSiteLocality_of_system (T : FiniteSystem d q) (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M) {e : ℕ → ℝ} (hl : SystemLocality T e)
    (he : Tendsto e atTop (𝓝 0)) : quasiSiteLocality T e := by
  let I := quasiInclusion d q
  have hi := quasiInclusion_dense d q
  exact ⟨siteLimit_tendsto I quasiInclusion_norm quasiInclusion_comp hi T hc hb hl he,
    fun _ _ hD _ hx _ hi' hz =>
      quasiSite_locality I quasiInclusion_norm quasiInclusion_comp hi T hc hb hx hl hD hi' hz,
    fun _ _ hx _ hi' hz =>
      siteLimit_locality I quasiInclusion_norm quasiInclusion_comp hi T hc hb hx hl he hi' hz⟩

include hq hr hf hθ in
theorem commuting_quasiLocality (hcomm : InteractionCommutes Φ) :
    let M := samplerBound β κ (∑ a, ‖F 0 a‖^2)
    let e := cutoffWeight R M
    Antitone e ∧ (∀ j, 0 ≤ e j) ∧
      Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1) * e j else 0) ∧
      quasiSiteLocality (lindbladSystem q β κ hκ Φ hΦ F) e ∧
      quasiSiteLocality (clockSystem q β κ hκ Φ hΦ F θ) e := by
  intro M e
  obtain ⟨hmono,h0,hs,hl,hc⟩ :=
    translated_commuting_locality β κ hκ Φ hΦ F hq R hr hcomm hf θ hθ
  have he := siteWeight_tendsto d e h0 hs
  obtain ⟨lb,cb⟩ := translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ
  exact ⟨hmono,h0,hs,
    quasiSiteLocality_of_system _ (lindbladSystem_structural q β κ hκ Φ hΦ F).2.2 lb hl he,
    quasiSiteLocality_of_system _ (clockSystem_structural q β κ hκ Φ hΦ F θ).2.2 cb hc he⟩

include hβ hq hR hr htr hf hθ in
theorem translated_quasiLocality :
    ∃ (e : ℕ → ℝ) (K c : ℝ), 0 < K ∧ 0 < c ∧ Antitone e ∧ (∀ j, 0 ≤ e j) ∧
      (∀ j, e j ≤ K * (1+(j:ℝ))^d * Real.exp (-c*j)) ∧
      Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1) * e j else 0) ∧
      quasiSiteLocality (lindbladSystem q β κ hκ Φ hΦ F) e ∧
      quasiSiteLocality (clockSystem q β κ hκ Φ hΦ F θ) e := by
  obtain ⟨e,K,c,hK,hc,hmono,h0,hdec,hs,hL,hC⟩ :=
    translated_finiteRange_locality β κ hκ Φ hΦ F hβ hq R hR hr htr hf θ hθ
  have he := siteWeight_tendsto d e h0 hs
  obtain ⟨lb,cb⟩ := translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ
  exact ⟨e,K,c,hK,hc,hmono,h0,hdec,hs,
    quasiSiteLocality_of_system _ (lindbladSystem_structural q β κ hκ Φ hΦ F).2.2 lb hL he,
    quasiSiteLocality_of_system _ (clockSystem_structural q β κ hκ Φ hΦ F θ).2.2 cb hC he⟩

end StationaryStates.Common
