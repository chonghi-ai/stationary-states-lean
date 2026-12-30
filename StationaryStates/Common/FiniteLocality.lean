import StationaryStates.Common.FiniteRangeLR
import StationaryStates.Common.InteractionTranslation
import StationaryStates.Common.LRThermal
import StationaryStates.Common.CommutingLocality

/-! Finite counterparts of B Lemma 3.3 for the two actual samplers.
Both are simultaneous bounds on every ambient algebra. -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

theorem cutoffProfile_eq_weight (R : ℕ) (M : ℝ) :
    cutoffProfile R M = cutoffWeight R M := rfl

variable {d q : ℕ} {α : Type} [Fintype α]
    (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)

theorem translated_commuting_locality (hq : 1 ≤ q) (R : ℕ) (hr : InteractionRange Φ R)
    (hc : InteractionCommutes Φ) (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ) :
    let M := samplerBound β κ (∑ l, ‖F 0 l‖^2)
    let e := cutoffWeight R M
    Antitone e ∧ (∀ j, 0 ≤ e j) ∧
      Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1) * e j else 0) ∧
      SystemLocality (lindbladSystem q β κ hκ Φ hΦ F) e ∧
      SystemLocality (clockSystem q β κ hκ Φ hΦ F θ) e := by
  intro M e
  have hm : 0 ≤ M := le_trans (by norm_num : (0:ℝ) ≤ 2) (samplerBound_ge_two _ _ _)
  exact ⟨cutoffWeight_antitone R M hm, cutoffWeight_nonneg R M hm, cutoffWeight_moment d R M,
    lindblad_commuting_locality β κ hκ Φ hΦ F hq _ hf.squareBound R hr hc,
    clock_commuting_locality β κ hκ Φ hΦ F θ hθ _ R hr hc⟩

theorem translated_finiteRange_locality (hβ : 0 < β) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ (e : ℕ → ℝ) (K c : ℝ), 0 < K ∧ 0 < c ∧ Antitone e ∧ (∀ j, 0 ≤ e j) ∧
      (∀ j, e j ≤ K * (1+(j:ℝ))^d * Real.exp (-c*j)) ∧
      Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1) * e j else 0) ∧
      SystemLocality (lindbladSystem q β κ hκ Φ hΦ F) e ∧
      SystemLocality (clockSystem q β κ hκ Φ hΦ F θ) e := by
  obtain ⟨S,hs,ht⟩ := exists_siteStrength_translate Φ hr htr.norm_eq
  let v := propagationSpeed d R S
  let C := 2 * Real.exp R
  let a := lrRate 1 v (driftRate β)
  let L := lrConstant β κ (∑ l, ‖F 0 l‖^2) C v a
  have hv : 0 < v := propagationSpeed_pos d R S hs
  have hC : 0 < C := by unfold C; positivity
  have ha : 0 < a := lrRate_pos one_pos hv (driftRate_pos hβ)
  have hc : 0 < a/2 := by positivity
  have hL : 0 < L := lrConstant_pos _ _ _ _ _ _ hf.squareBound.nonneg hC
  obtain ⟨K,hK,hb⟩ := expEnvelope_bound d L (a/2) θ hL hc
  have hl : FiniteLR Φ C 1 v := finiteRange_LR Φ hΦ hq R hr hR S hs ht
  exact ⟨_,K,_,hK,hc,expEnvelope_antitone d L _ θ hL hc,expEnvelope_nonneg d L _ θ hL hc hθ,
    hb, expEnvelope_moment d L _ θ hL hc hθ,
    lr_positive_profiles β κ hβ hκ Φ hΦ F hq _ hf.squareBound C 1 v hC one_pos hv hl θ hθ⟩

end StationaryStates.Common
