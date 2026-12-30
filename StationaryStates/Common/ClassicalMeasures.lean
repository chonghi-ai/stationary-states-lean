import StationaryStates.Common.OrbitSpinNonconvergence
import StationaryStates.Common.ClassicalExample

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable (β κ J : ℝ) (hβ : 0 < β) (hκ : 0 < κ) (hJ : 0 < J)
    {threshold : ℝ} {plus minus : DlrLaw}
    (hks : KSFlipInput β J threshold plus minus)
    (htemp : threshold < β*J) (horder : 24*J ≤ β*κ^2)

include hβ hJ hks htemp horder in
theorem ising_nonconvergence_measures :
    ∃ P, ∃ hp : QuasiDynamics (isingSystem β κ J hκ) P, QuasiTranslation P ∧
      SpinMeasureNonconvergence β J hp plus minus := by
  obtain ⟨P,hp,ht,h⟩ := propositionA94 β κ J hβ hκ hJ hks htemp horder
  exact ⟨P,hp,ht,h.measures hp⟩

include hβ hJ hks htemp horder in
theorem ising_nonconvergence_all {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2}
    (hp : QuasiDynamics (isingSystem β κ J hκ) P) :
    SpinMeasureNonconvergence β J hp plus minus := by
  obtain ⟨S,_,⟨_,hu,ht⟩,_⟩ := translated_dynamics_unique β κ hβ hκ (isingInteraction J)
    (isingInteraction_hermitian J) isingCouplings (by decide) (by decide) 1 le_rfl
    (isingInteraction_range J) (isingInteraction_translates J) isingCouplings_translates 1 zero_le_one
  have hP : QuasiTranslation P := by
    constructor
    · intro v t ht' A
      rw [hu.eq hp t ht']
      exact ht.1 v t ht' A
    · intro ν hi t ht' v A
      rw [hu.eq hp t ht']
      exact ht.2 ν hi t ht' v A
  exact (nonconvergence_of_spin β κ J hβ hκ hJ hks htemp horder hp hP
    (isingSpinFlipFlow β κ J hκ hp)).measures hp

end StationaryStates.Common
