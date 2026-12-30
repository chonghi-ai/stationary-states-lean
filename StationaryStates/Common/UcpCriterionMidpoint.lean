import StationaryStates.Common.BalanceCriterion
import StationaryStates.Common.KmsEntireDense

/-! B, Proposition 6.6. Keep the chosen scale and the prescribed tail sum
when passing from finite-volume production to stationarity at each site. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Filter Topology

variable {d q : ℕ} [NeZero q] (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {e : ℕ → ℝ} {R : ℕ} {b cB cA M : ℝ} {L : ℕ → ℕ}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ}

/-- The bounds refer to the actual midpoint and the same sequence throughout. -/
def MidpointCriterion (e : ℕ → ℝ) (R : ℕ) (L : ℕ → ℕ)
    (hν : QuasiState ν) (hω : QuasiState ω) : Prop :=
  EntireKMS β (thermalLimit (quasiInclusion d q) Φ) ν ∧
  QuasiSiteStationary T ν ∧
  (∀ i, 0 ≤ boxJ T β Φ (hν.midpoint hω) i (i + L i) ∧
    boxJ T β Φ (hν.midpoint hω) i (i + L i) ≤ ∑' k, scaleErrors d R (balanceVolume β Φ) e L i k) ∧
  Tendsto (fun i => boxJ T β Φ (hν.midpoint hω) i (i + L i)) atTop (𝓝 0)

theorem UniformBalance.midpoint_criterion (h : UniformBalance T β Φ e R cB cA)
    (hd : 1 ≤ d) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (hβ : 0 ≤ β)
    (hΦ : ∀ Z, (Φ Z).IsHermitian) (htr : InteractionTranslates Φ) (h0 : Φ ∅ = 0)
    (he : ∀ j, 0 ≤ e j) (hc : SystemCompatible T) (hb : SystemBound T M)
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q} (hp : QuasiDynamics T P)
    (hsmall : FiniteRateBound T β Φ b)
    (heq : ∀ ξ, QuasiState ξ → (QuasiSiteStationary T ξ ↔
      DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ξ))
    (hω : QuasiState ω) (hk : EntireKMS β (thermalLimit (quasiInclusion d q) Φ) ω)
    (hw : ∀ Y : Finset (Fin d → ℤ),
      gibbsLowerWeight q Y.card β (originInteractionNorm Φ) • (1 : LocalObs Y q) ≤
        (hω.density Y).mat)
    (hsc : ScaleCriterion d R (balanceVolume β Φ) e L) (hn : QuasiStationary T ν) :
    MidpointCriterion T β Φ e R L hn.1 hω := by
  have ha := thermalAction_lattice Φ hΦ (NeZero.pos q) R hr hR htr
  have hs := (heq ω hω).mpr (hk.dense ha)
  have hμ := hn.1.midpoint hω
  have hsize := entropySize_midpoint β Φ hn.1 hω hβ h0 (originInteractionNorm_nonneg Φ)
    (originInteractionNorm_strength Φ hr htr) hw
  have hu := h.criterion T β Φ hμ e hd hR hβ he hsmall hsc
    (hn.midpoint (hs.stationary hω hp)) hsize
  have hl (i : ℕ) := boxJ_nonneg T β Φ hμ (balanceVolume β Φ) hsize hsmall
    (Nat.le_add_right i (L i))
  have hz := hsc.2.2.2.2
  have hm := site_of_nested_decay T β Φ hμ hc hb hp hsmall (fun Y hY => (hsize Y hY).1)
    L _ hz hu
  have hν := hm.midpoint_cancel_right T hs
  exact ⟨(denseKMS_iff_entireKMS ha).mp ((heq ν hn.1).mp hν),hν,fun i => ⟨hl i,hu i⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz hl hu⟩

end StationaryStates.Common
