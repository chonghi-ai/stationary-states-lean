import StationaryStates.Common.OrbitMidpointSize
import StationaryStates.Common.OrbitCovariantModel
import StationaryStates.Common.KmsInvariance
import StationaryStates.Common.MixingConclusion

/-! The auxiliary state in B, Section 6 works simultaneously for both
samplers, for every initial state and every nonempty finite region. -/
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

    (h0 : Φ ∅ = 0) (hF : ∀ x a, (F x a).IsHermitian)

open scoped MatrixOrder ComplexOrder

theorem QuasiStationary.midpoint {T : FiniteSystem d q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiStationary T ν) (hω : QuasiStationary T ω) :
    QuasiStationary T (midpointState ν ω) :=
  ⟨hν.1.midpoint hω.1,midpoint_generator hν.2 hω.2⟩

theorem QuasiSiteStationary.stationary {T : FiniteSystem d q}
    {ν : QuasiLocal d q →L[ℂ] ℂ} (h : QuasiSiteStationary T ν) (hν : QuasiState ν)
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q} (hp : QuasiDynamics T P) :
    QuasiStationary T ν := ⟨hν,(hp.2.2.2.2.2.2.2.2 ν).mpr (h.fixed hp)⟩

include hβ hd hq hR hr htr hf hθ h0 hF

set_option maxHeartbeats 1200000 in
theorem translated_regularized :
    let L := lindbladSystem q β κ hκ Φ hΦ F
    let C := clockSystem q β κ hκ Φ hΦ F θ
    let S := originInteractionNorm Φ
    ∃ ω : QuasiLocal d q →L[ℂ] ℂ,
      EntireKMS β (thermalLimit (quasiInclusion d q) Φ) ω ∧
      QuasiStationary L ω ∧ QuasiStationary C ω ∧
      ∀ ν : QuasiLocal d q →L[ℂ] ℂ, QuasiState ν →
      (QuasiStationary L ν → QuasiStationary L (midpointState ν ω)) ∧
      (QuasiStationary C ν → QuasiStationary C (midpointState ν ω)) ∧
      ∃ hμ : QuasiState (midpointState ν ω), ∀ X : Finset (Fin d → ℤ), X.Nonempty →
        let M := (hμ.density X).mat
        let b := (gibbsVolumeRate q β S + 1) * X.card
        M.PosDef ∧ 0 ≤ -cfc Real.log M ∧ -cfc Real.log M ≤ b • (1 : LocalObs X q) ∧
        (∀ D ⊆ X.powerset, β*‖∑ Z ∈ D, ambientInteraction Φ X Z‖ ≤ b/2) ∧
        (letI : CStarAlgebra (LocalObs X q) := {}
         realOscillation (cfc Real.log M + β • boxHamiltonian X q Φ) ≤ b) := by
  intro L C S
  obtain ⟨ω,hω,hk,he,hb⟩ := faithful_kms_exists β hβ.le Φ hΦ R hr hR htr
  obtain ⟨_,_,hp,hc⟩ := translated_dynamics β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ
  have hL := (kms_lindblad_site β κ hβ hκ Φ hΦ F hq R hR hr htr hf hF hk).stationary hω hp
  have hC := (kms_clock_site β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ hF hk).stationary hω hc
  exact ⟨ω,he,hL,hC,fun ν hν => ⟨fun hl => hl.midpoint hL,fun hw => hw.midpoint hC,
    hν.midpoint hω,fun X hx => midpoint_size β hβ.le Φ h0 (originInteractionNorm_nonneg Φ)
      (originInteractionNorm_strength Φ hr htr) hν hω X hx (hb X).1⟩⟩

end StationaryStates.Common
