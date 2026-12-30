import StationaryStates.Common.OrbitNestedDecay

/-! B Proposition 6.6. Regularize any stationary state by the faithful
KMS state, apply the summed estimate and cancel the added component. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d q : ℕ} [NeZero q] (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {μ : QuasiLocal d q →L[ℂ] ℂ} (hμ : QuasiState μ)

theorem QuasiSiteStationary.midpoint_cancel_right {ν ω : QuasiLocal d q →L[ℂ] ℂ}
    (hm : QuasiSiteStationary T (midpointState ν ω)) (hw : QuasiSiteStationary T ω) :
    QuasiSiteStationary T ν := by
  intro x B
  have h := hm x B
  rw [midpointState_apply,hw,add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

variable (hΦ : ∀ Z, (Φ Z).IsHermitian) (hβ : 0 ≤ β)
    (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R)
    (htr : InteractionTranslates Φ) (h0 : Φ ∅ = 0)
    (hc : SystemCompatible T) {M : ℝ} (hb : SystemBound T M)
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q} (hp : QuasiDynamics T P)
    {b : ℝ} (hsmall : FiniteRateBound T β Φ b)
    (heq : ∀ ν, QuasiState ν → (QuasiSiteStationary T ν ↔
      DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ν))

include hΦ hβ hr hR htr h0 hc hb hp hsmall heq

theorem NestedDecay.kms (h : NestedDecay T β Φ) (ν : QuasiLocal d q →L[ℂ] ℂ) :
    QuasiStationary T ν ↔ DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ν := by
  constructor
  · intro hn
    obtain ⟨ω,hw,_,hk,hfaith⟩ := faithful_kms_exists β hβ Φ hΦ R hr hR htr
    have hω := (heq ω hw).mpr (hk.dense (thermalAction_lattice Φ hΦ (NeZero.pos q) R hr hR htr))
    have hs := entropySize_midpoint β Φ hn.1 hw hβ h0 (originInteractionNorm_nonneg Φ)
      (originInteractionNorm_strength Φ hr htr) (fun Y => (hfaith Y).1)
    obtain ⟨ℓ,Θ,hΘ,havg⟩ := h _ (hn.1.midpoint hw) (hn.midpoint (hω.stationary hw hp)) hs
    have hm := site_of_nested_decay T β Φ (hn.1.midpoint hw) hc hb hp hsmall
      (fun Y hY => (hs Y hY).1) ℓ Θ hΘ havg
    exact (heq ν hn.1).mp (hm.midpoint_cancel_right T hω)
  · intro hk
    exact ((heq ν hk.1).mpr hk).stationary hk.1 hp

end StationaryStates.Common
