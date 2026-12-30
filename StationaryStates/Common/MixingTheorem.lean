import StationaryStates.Common.MixingModels
import StationaryStates.Common.ScaleModels
import StationaryStates.Common.KmsInvariance
import StationaryStates.Common.MixingConclusion

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)
    (hF : ∀ x a, (F x a).IsHermitian)
    (x : Fin d → ℤ) {ω : QuasiLocal d q →L[ℂ] ℂ}

def QuasiMixingTheorem (T : FiniteSystem d q) (P : BoxPredual d q) (γ : BoxEquilibrium d q)
    (β : ℝ) (τ : QuasiLocal d q → ℝ → QuasiLocal d q) : Prop :=
  ∃ W, QuasiDynamics T W ∧
    (BoxMixing P γ → ∃ ω, QuasiEquilibrium T W γ β τ ω) ∧
    (∀ C b α : ℝ, 0 < C → 0 < b → 0 < α → BoxMixingRate P γ C b α →
      ∃ ω, QuasiEquilibrium T W γ β τ ω ∧ QuasiRate W ω α)

include hq htr hr hR in
theorem quasiMixing_of_scales {T : FiniteSystem d q} (P : BoxPredual d q)
    (hp : BoxTraceDual T P) (hg : ∀ Y D y, GKForm (T Y D y))
    {M : ℝ} (hM : 2 ≤ M) {e : ℕ → ℝ} {W : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (hw : QuasiFlowScales T W M e)
    (hs : ∀ ν, GaussianKMS β (thermalLimit (quasiInclusion d q) Φ) ν → QuasiSiteStationary T ν) :
    QuasiMixingTheorem T P (gibbsBoxes β Φ hΦ) β (thermalLimit (quasiInclusion d q) Φ) := by
  let γ := gibbsBoxes β Φ hΦ
  have h (hm : BoxMixing P γ) := MixingApproximation.equilibrium β Φ hΦ hq R hr hR htr hs hw.1
    (BoxMixing.approximation P γ hw hp hg hq hM hm)
  refine ⟨W, hw.1, h,?_⟩
  intro C b a hC hb ha hm
  obtain ⟨ν,hν⟩ := h (BoxMixingRate.mixing P γ hm hb ha)
  exact ⟨ν,hν,BoxMixingRate.local P γ hw hp hg hq hC hb hM hm hν.1.1 hν.2.2.1⟩

/- B Proposition 2.5 and Corollary 2.6, with the mixing hypothesis on the
finite trace predual as stated. Either conclusion applies independently. -/
include hβ hd hq hR hr htr hf hθ hF in
set_option maxHeartbeats 1200000 in
theorem translated_box_mixing :
    let γ := gibbsBoxes β Φ hΦ
    let τ := thermalLimit (quasiInclusion d q) Φ
    QuasiMixingTheorem (lindbladSystem q β κ hκ Φ hΦ F) (lindbladBoxes β κ hκ Φ hΦ F) γ β τ ∧
    QuasiMixingTheorem (clockSystem q β κ hκ Φ hΦ F θ) (clockBoxes β κ hκ Φ hΦ F θ) γ β τ := by
  obtain ⟨e,_,_,_,_,_,_,_,_,_,_,hl,hc⟩ := translated_flow_scales β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ
  have hM := samplerBound_ge_two β κ (∑ a, ‖F 0 a‖ ^ 2)
  exact ⟨quasiMixing_of_scales β Φ hΦ hq R hR hr htr _
    (lindbladBoxes_dual β κ hκ Φ hΦ F) (lindbladSystem_gk q β κ hκ Φ hΦ F) hM hl
    (fun _ => kms_lindblad_site β κ hβ hκ Φ hΦ F hq R hR hr htr hf hF),
    quasiMixing_of_scales β Φ hΦ hq R hR hr htr _ (clockBoxes_dual β κ hκ Φ hΦ F θ)
    (clockSystem_gk q β κ hκ Φ hΦ F θ hθ) hM hc (fun _ => kms_clock_site β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ hF)⟩

end StationaryStates.Common
