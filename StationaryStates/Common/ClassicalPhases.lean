import StationaryStates.Common.UcpDlrIsing
import StationaryStates.Common.OrbitSpinIntegral

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory

def IsingMixture (plus minus : SpinMeasure) (ν : QuasiLocal 2 2 →L[ℂ] ℂ) : Prop :=
  ∃ a ∈ Set.Icc (0:ℝ) 1, ∀ A,
    ν A = (a:ℂ) * (∫ η, isingSymbol A η ∂(plus : Measure IsingOmega)) +
      ((1-a:ℝ):ℂ) * (∫ η, isingSymbol A η ∂(minus : Measure IsingOmega))

theorem isingSegment_integral (plus minus : SpinMeasure) (ν : QuasiLocal 2 2 →L[ℂ] ℂ) :
    IsingSegment (measureLaw plus) (measureLaw minus) ν ↔ IsingMixture plus minus ν := by
  rw [isingSegment_iff_convex (spinIntegral_represents plus) (spinIntegral_represents minus)]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,fun _ => rfl⟩
  · rintro ⟨a,ha,hν⟩
    exact ⟨a,ha,ContinuousLinearMap.ext hν⟩

variable {α : Type} [Fintype α]
    (β κ J : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (F : (x : Fin 2 → ℤ) → α → LocalObs {x} 2) (hf : SiteTranslates F)
    (hF : ∀ x a, (F x a).IsHermitian)
    (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤)
    (θ : ℝ) (hθ : 0 < θ)

include hβ hf hF hgen hθ in
theorem ising_stationary_integral {plus minus : SpinMeasure}
    (hah : AizenmanHiguchi β J (measureLaw plus) (measureLaw minus))
    (ν : QuasiLocal 2 2 →L[ℂ] ℂ) :
    let Φ := isingInteraction J
    let hΦ := isingInteraction_hermitian J
    (QuasiStationary (lindbladSystem 2 β κ hκ Φ hΦ F) ν ↔ IsingMixture plus minus ν) ∧
    (QuasiStationary (clockSystem 2 β κ hκ Φ hΦ F θ) ν ↔ IsingMixture plus minus ν) := by
  obtain ⟨hL,hC⟩ := corollaryB23 β κ J hβ hκ F hf hF hgen θ hθ hah ν
  exact ⟨hL.trans (isingSegment_integral _ _ ν),hC.trans (isingSegment_integral _ _ ν)⟩

end StationaryStates.Common
