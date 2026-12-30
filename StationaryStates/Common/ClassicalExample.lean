import StationaryStates.Common.ClassicalKS
import StationaryStates.Common.IsingDynamics

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable (β κ J : ℝ) (hβ : 0 < β) (hκ : 0 < κ) (hJ : 0 < J)
    {threshold : ℝ} {plus minus : DlrLaw}
    (hks : KSFlipInput β J threshold plus minus)
    (htemp : threshold < β*J) (horder : 24*J ≤ β*κ^2)

include hβ hJ hks htemp horder in
theorem propositionA94 :
    ∃ P, QuasiDynamics (isingSystem β κ J hκ) P ∧ QuasiTranslation P ∧
      IsingNonconvergence β J P plus minus := by
  obtain ⟨P,_,⟨hp,_,ht⟩,_⟩ := translated_dynamics_unique β κ hβ hκ (isingInteraction J)
    (isingInteraction_hermitian J) isingCouplings (by decide) (by decide) 1 le_rfl
    (isingInteraction_range J) (isingInteraction_translates J) isingCouplings_translates 1 zero_le_one
  exact ⟨P,hp,ht,nonconvergence_of_spin β κ J hβ hκ hJ hks htemp horder hp ht
    (isingSpinFlipFlow β κ J hκ hp)⟩

include hβ hJ hks htemp in
theorem ising_critical_width (hwidth : β*κ^2 = 24*J) :
    ∃ P, QuasiDynamics (isingSystem β κ J hκ) P ∧ IsingNonconvergence β J P plus minus := by
  obtain ⟨P,hp,_,hm⟩ := propositionA94 β κ J hβ hκ hJ hks htemp hwidth.ge
  exact ⟨P,hp,hm⟩

end StationaryStates.Common
