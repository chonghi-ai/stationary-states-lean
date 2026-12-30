import StationaryStates.Common.ClassicalFlip

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

def KSFlipInput (β J threshold : ℝ) (plus minus : DlrLaw) : Prop :=
  threshold < β*J →
    DlrProbability plus ∧ DlrProbability minus ∧ IsingDLR β J plus ∧ IsingDLR β J minus ∧
      plus ≠ minus ∧
      ∀ r : ℝ → ℝ, IsingRateConditions β J r →
        ∀ S : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2, SpinFlipFlow S J r →
          Dense (spinTwoPhases S plus minus)

def IsingNonconvergence (β J : ℝ) (P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2)
    (plus minus : DlrLaw) : Prop :=
  DlrProbability plus ∧ DlrProbability minus ∧ IsingDLR β J plus ∧ IsingDLR β J minus ∧
    plus ≠ minus ∧
    ∃ G : Set TIClassical, Dense G ∧ IsGδ G ∧
      ∀ m ∈ G, QuasiInvariant (classicalLift m) ∧
        MapClusterPt plus atTop (spinLaw P m) ∧ MapClusterPt minus atTop (spinLaw P m) ∧
        (¬ ∃ ξ, Tendsto (quasiWeakOrbit P (classicalLift m)) atTop (𝓝 ξ)) ∧
        (∃ ω, QuasiCluster P (classicalLift m) ω) ∧
        ∀ ω, QuasiCluster P (classicalLift m) ω →
          QuasiInvariant ω ∧ EntireKMS β (thermalLimit (quasiInclusion 2 2) (isingInteraction J)) ω

variable (β κ J : ℝ) (hβ : 0 < β) (hκ : 0 < κ) (hJ : 0 < J)
    {threshold : ℝ} {plus minus : DlrLaw}
    (hks : KSFlipInput β J threshold plus minus)
    (htemp : threshold < β*J) (horder : 24*J ≤ β*κ^2)

include hβ hJ hks htemp horder in
theorem nonconvergence_of_spin {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2}
    (hp : QuasiDynamics (isingSystem β κ J hκ) P) (ht : QuasiTranslation P)
    (hs : SpinFlipFlow P J (isingRate β κ)) : IsingNonconvergence β J P plus minus := by
  obtain ⟨h₁,h₂,h₃,h₄,hsep,hden⟩ := hks htemp
  exact ⟨h₁,h₂,h₃,h₄,hsep,ising_two_limits β κ J hβ hκ hp ht hsep
    (hden _ ((ising_rate_conditions_iff β κ J hκ hJ).mpr horder) P hs)⟩

end StationaryStates.Common
