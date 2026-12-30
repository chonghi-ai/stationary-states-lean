import StationaryStates.Common.UcpLayerResult
import StationaryStates.Common.OrbitNestedDecay
import StationaryStates.Common.BalanceRecursion

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q]
    (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {D Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ} {R j : ℕ}
    {μ : QuasiLocal d q →L[ℂ] ℂ} (hμ : QuasiState μ)
    (e : ℕ → ℝ) (c : ℝ)
    {M cB cA b : ℝ} (hd : 1 ≤ d) (hR : 1 ≤ R) (hr : InteractionRange Φ R)
    (hβ : 0 ≤ β) (hΦ : ∀ Z, (Φ Z).IsHermitian) (htr : InteractionTranslates Φ)
    (h0 : Φ ∅ = 0) (hS : SystemSupport T) (h1 : SystemKillsOne T) (hc : SystemCompatible T)
    (hb : SystemBound T M) (hl : SystemLocality T e) (he : ∀ j, 0 ≤ e j) (hm : Antitone e)
    (ht : Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1)*e j else 0))
    (hg : quasiGeneratorLimit T) (hlog : NestedLogMonotone T) (hB : 0 ≤ cB) (hA : 0 ≤ cA)
    (hloss : FiniteLayerLoss T β Φ cB cA) (hsmall : FiniteRateBound T β Φ b)

def balanceVolume := gibbsVolumeRate q β (originInteractionNorm Φ) + 1

def UniformBalance (R : ℕ) (cB cA : ℝ) : Prop :=
  0 ≤ cB ∧ 0 ≤ cA ∧
  ∀ (μ : QuasiLocal d q →L[ℂ] ℂ) (hμ : QuasiState μ), QuasiStationary T μ →
    EntropySize β Φ hμ (balanceVolume β Φ) →
    BoxBalance T β Φ hμ e (balanceVolume β Φ) R cB cA

include hβ in
theorem balanceVolume_nonneg : 0 ≤ balanceVolume β Φ :=
  add_nonneg (gibbsVolumeRate_nonneg hβ (originInteractionNorm_nonneg Φ)) zero_le_one

include hd hr hβ hΦ htr h0 hS h1 hc hb hl he hm ht hg hlog hB hA hloss in
theorem uniformBalance_of_locality : UniformBalance T β Φ e R cB cA := by
  refine ⟨hB,hA,?_⟩
  intro ν hν hst hsize
  have hq := quasiSiteLocality_of_system T hc hb hl (siteWeight_tendsto d e he ht)
  have hp := balanceVolume_nonneg β Φ hβ
  have hn := nestedEntropy_transfer T β Φ hν e _ hβ hp hS h1 hc hl he hm hr hlog hsize
  have hw := layerBounds T β Φ hν hc hb hS h1 hq he hβ hΦ h0
    (originInteractionNorm_strength Φ hr htr) (originInteractionNorm_nonneg Φ)
    le_rfl hB hA hsize hloss
  exact lemmaB64 T β Φ hν e _ hc hb h1 hS hq he hm hp hd ht hsize hg hst hn hw

include hd hR hβ he hsmall in
theorem UniformBalance.criterion (h : UniformBalance T β Φ e R cB cA)
    {L : ℕ → ℕ} (hscale : ScaleCriterion d R (balanceVolume β Φ) e L)
    (hst : QuasiStationary T μ) (hsize : EntropySize β Φ hμ (balanceVolume β Φ)) (i : ℕ) :
    boxJ T β Φ hμ i (i+L i) ≤ ∑' k, scaleErrors d R (balanceVolume β Φ) e L i k :=
  boxJ_criterion T β Φ hμ e _ (balanceVolume_nonneg β Φ hβ) h.1 h.2.1 hsize hsmall
    (h.2.2 _ hμ hst hsize) hd hR he hscale i

include hd hR hβ he hsmall in
theorem UniformBalance.decay (h : UniformBalance T β Φ e R cB cA)
    {L : ℕ → ℕ} (hscale : ScaleCriterion d R (balanceVolume β Φ) e L) : NestedDecay T β Φ :=
  fun _ hν hst hsize => ⟨L,_,hscale.2.2.2.2,h.criterion T β Φ hν e hd hR hβ he hsmall hscale hst hsize⟩

end StationaryStates.Common
