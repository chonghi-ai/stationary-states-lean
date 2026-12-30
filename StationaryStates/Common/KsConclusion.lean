import StationaryStates.Common.KsTransfer

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable (β κ J : ℝ) (hβ : 0 < β) (hκ : 0 < κ) (hJ : 0 < J)
    {threshold : ℝ} {p q : SpinMeasure}
    (hks : KSClassicalInput β J threshold (isingRate β κ) p q)
    (htemp : threshold < β*J) (horder : 24*J ≤ β*κ^2)

include hβ hJ hks htemp horder in
theorem ksNonconvergence {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2}
    (hp : QuasiDynamics (isingSystem β κ J hκ) P) (ht : QuasiTranslation P) :
    IsingNonconvergence β J P (measureLaw p) (measureLaw q) := by
  obtain ⟨hne,hp₁,hq₁,hd⟩ := hks htemp ((ising_rate_conditions_iff β κ J hκ hJ).mpr horder)
  have he : measureLaw p ≠ measureLaw q := fun h => hne (measureLaw_injective h)
  exact ⟨measureLaw_probability p,measureLaw_probability q,hp₁,hq₁,he,
    ising_two_limits β κ J hβ hκ hp ht he (ksDenseTransfer β κ J hκ hp hd)⟩

include hβ hJ hks htemp horder in
theorem ksNonconvergence_all {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2}
    (hp : QuasiDynamics (isingSystem β κ J hκ) P) :
    SpinMeasureNonconvergence β J hp (measureLaw p) (measureLaw q) := by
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
  exact (ksNonconvergence β κ J hβ hκ hJ hks htemp horder hp hP).measures hp

include hβ hJ hks htemp horder in
theorem propositionA94_classical :
    ∃ P, ∃ hp : QuasiDynamics (isingSystem β κ J hκ) P, QuasiTranslation P ∧
      SpinMeasureNonconvergence β J hp (measureLaw p) (measureLaw q) := by
  obtain ⟨P,_,⟨hp,_,ht⟩,_⟩ := translated_dynamics_unique β κ hβ hκ (isingInteraction J)
    (isingInteraction_hermitian J) isingCouplings (by decide) (by decide) 1 le_rfl
    (isingInteraction_range J) (isingInteraction_translates J) isingCouplings_translates 1 zero_le_one
  exact ⟨P,hp,ht,(ksNonconvergence β κ J hβ hκ hJ hks htemp horder hp ht).measures hp⟩

end StationaryStates.Common
