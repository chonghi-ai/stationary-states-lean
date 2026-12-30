import StationaryStates.Common.ClassicalLift
import StationaryStates.Common.IsingNorm
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Projective

/-! Cylinder probabilities of genuine Borel probability measures on
the product spin space. These coordinates are continuous in the weak
topology and their consistency follows from finite cylinder integrals. -/
open MeasureTheory Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ENNReal

abbrev IsingOmega := (Fin 2 → ℤ) → Fin 2
abbrev SpinMeasure := ProbabilityMeasure IsingOmega
abbrev SpinLaw := {p : DlrLaw // DlrProbability p}

def spinCylinderSet (Y : Finset (Fin 2 → ℤ)) (σ : Config Y 2) : Set IsingOmega :=
  {η | isingAssign Y η = σ}

theorem spinCylinder_measurable (Y : Finset (Fin 2 → ℤ)) (σ : Config Y 2) :
    MeasurableSet (spinCylinderSet Y σ) :=
  (isingAssign_continuous Y).measurable (measurableSet_singleton σ)

def measureLaw (μ : SpinMeasure) : DlrLaw :=
  fun Y σ => (μ : Measure IsingOmega).real (spinCylinderSet Y σ)

theorem measureLaw_event (μ : SpinMeasure) (Y : Finset (Fin 2 → ℤ)) (σ : Config Y 2) :
    measureLaw μ Y σ = ∫ η, if isingAssign Y η = σ then (1:ℝ) else 0 ∂μ := by
  rw [measureLaw,← integral_indicator_one (spinCylinder_measurable Y σ)]
  simp [spinCylinderSet,Set.indicator]

theorem measureLaw_continuous : Continuous measureLaw := by
  refine continuous_pi fun Y => continuous_pi fun σ => ?_
  let f : C(IsingOmega,ℝ) := ⟨fun η => if isingAssign Y η = σ then 1 else 0,
    (continuous_of_discreteTopology (f := fun τ => if τ = σ then (1:ℝ) else 0)).comp
      (isingAssign_continuous Y)⟩
  simp_rw [measureLaw_event]
  exact ProbabilityMeasure.continuous_integral_continuousMap f

theorem measureLaw_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : SpinMeasure) (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → E) :
    (∫ η, f (isingAssign Y η) ∂μ) = ∑ σ, measureLaw μ Y σ • f σ := by
  let g (σ : Config Y 2) := (spinCylinderSet Y σ).indicator (fun _ => f σ)
  have he (η : IsingOmega) : f (isingAssign Y η) = ∑ σ, g σ η := by
    simp [g,spinCylinderSet,Set.indicator,eq_comm]
    rw [Finset.sum_eq_single (isingAssign Y η)]
    · simp
    · intro τ _ h
      exact if_neg h
    · simp
  have hi (σ : Config Y 2) : Integrable (g σ) (μ : Measure IsingOmega) :=
    (integrable_const _).indicator (spinCylinder_measurable Y σ)
  rw [show (fun η => f (isingAssign Y η)) = _ from funext he,
    integral_finset_sum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun σ _ => integral_indicator_const _ (spinCylinder_measurable Y σ)

theorem measureLaw_probability (μ : SpinMeasure) : DlrProbability (measureLaw μ) := by
  refine ⟨fun _ _ => measureReal_nonneg,fun Y => ?_,fun X Y h σ => ?_⟩
  · simpa using (measureLaw_integral μ Y (fun _ => (1:ℝ))).symm
  · let f (τ : Config Y 2) := if restrictCfg h τ = σ then (1:ℝ) else 0
    have hi := measureLaw_integral μ Y f
    have he (u : Config X 2 × Config (Y \ X) 2) : restrictCfg h ((splitCfg h 2).symm u) = u.1 :=
      congrArg Prod.fst ((splitCfg h 2).apply_symm_apply u)
    rw [measureLaw_event]
    refine hi.trans ?_
    rw [← Equiv.sum_comp (splitCfg h 2).symm, Fintype.sum_prod_type]
    simp [f,he]

end StationaryStates.Common
