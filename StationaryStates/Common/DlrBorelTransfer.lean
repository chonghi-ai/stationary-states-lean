import StationaryStates.Common.DlrBorelEquiv
import StationaryStates.Common.KsConclusion

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {α : Type} [Fintype α] (β κ J : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (F : (x : Fin 2 → ℤ) → α → LocalObs {x} 2)
    (hf : SiteTranslates F) (hF : ∀ x a, (F x a).IsHermitian)
    (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤) (θ : ℝ) (hθ : 0 < θ)

include hβ hf hF hgen hθ in
theorem corollaryB23_borel {p q : SpinMeasure} (h : BorelPhaseInput β J p q)
    (ν : QuasiLocal 2 2 →L[ℂ] ℂ) :
    let Φ := isingInteraction J
    let hΦ := isingInteraction_hermitian J
    (QuasiStationary (lindbladSystem 2 β κ hκ Φ hΦ F) ν ↔
      IsingSegment (measureLaw p) (measureLaw q) ν) ∧
    (QuasiStationary (clockSystem 2 β κ hκ Φ hΦ F θ) ν ↔
      IsingSegment (measureLaw p) (measureLaw q) ν) :=
  corollaryB23 β κ J hβ hκ F hf hF hgen θ hθ (borelPhase_transfer h) ν

/-- A classical orbit at the given rate and the two specified Gibbs phases.
    No conditional probability of a null atom is used. -/
def KSBorelInput (β J threshold : ℝ) (r : ℝ → ℝ) (p q : SpinMeasure) : Prop :=
  threshold < β*J → IsingRateConditions β J r →
    p ≠ q ∧ BorelGibbs β J p ∧ BorelGibbs β J q ∧ Dense (ksClassicalPairs J r p q)

theorem ksBorel_transfer {threshold : ℝ} {r : ℝ → ℝ} {p q : SpinMeasure} :
    KSBorelInput β J threshold r p q ↔ KSClassicalInput β J threshold r p q := by
  unfold KSBorelInput KSClassicalInput
  simp only [dlrBorel_iff]

variable (hJ : 0 < J) {threshold : ℝ} {p q : SpinMeasure}
    (hks : KSBorelInput β J threshold (isingRate β κ) p q)
    (htemp : threshold < β*J) (horder : 24*J ≤ β*κ^2)

include hβ hJ hks htemp horder in
theorem propositionA94_borel :
    ∃ P, ∃ hp : QuasiDynamics (isingSystem β κ J hκ) P, QuasiTranslation P ∧
      SpinMeasureNonconvergence β J hp (measureLaw p) (measureLaw q) :=
  propositionA94_classical β κ J hβ hκ hJ ((ksBorel_transfer β J).mp hks) htemp horder

include hβ hJ hks htemp horder in
theorem propositionA94_borel_all {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2}
    (hp : QuasiDynamics (isingSystem β κ J hκ) P) :
    SpinMeasureNonconvergence β J hp (measureLaw p) (measureLaw q) :=
  ksNonconvergence_all β κ J hβ hκ hJ ((ksBorel_transfer β J).mp hks) htemp horder hp

end StationaryStates.Common
