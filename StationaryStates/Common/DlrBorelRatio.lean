import StationaryStates.Common.DlrJointRatio

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {X Y W Z : Finset (Fin 2 → ℤ)} {β J : ℝ} {μ : SpinMeasure}
open scoped ENNReal NNReal

def dlrOuter (μ : SpinMeasure) (X : Finset (Fin 2 → ℤ)) (σ : Config Y 2) :
    Measure IsingOmega :=
  ((μ : Measure IsingOmega).restrict (spinCylinderSet Y σ)).map (dlrMask X)

theorem dlrOuter_finite (μ : SpinMeasure) (X : Finset (Fin 2 → ℤ)) (σ : Config Y 2) :
    IsFiniteMeasure (dlrOuter μ X σ) := by unfold dlrOuter; infer_instance

theorem dlrOuter_real (μ : SpinMeasure) (X : Finset (Fin 2 → ℤ)) (σ : Config Y 2)
    {E : Set IsingOmega} (he : MeasurableSet E) :
    (dlrOuter μ X σ).real E = dlrJoint μ X σ E := by
  rw [dlrOuter,Measure.real_def,Measure.map_apply (dlrMask_measurable _) he,
    Measure.restrict_apply ((dlrMask_measurable _) he),dlrJoint,Measure.real_def]

theorem dlrBorel_ext {p q : Measure IsingOmega} [IsFiniteMeasure p] [IsFiniteMeasure q]
    (h : ∀ Z a, p.real (spinCylinderSet Z a) = q.real (spinCylinderSet Z a)) : p = q := by
  let P (Y : Finset (Fin 2 → ℤ)) := p.map (isingAssign Y)
  have hm : IsProjectiveLimit (α := fun _ : Fin 2 → ℤ => Fin 2) p P := fun _ => rfl
  apply hm.unique
  intro Z
  apply Measure.ext_of_singleton
  intro a
  change q.map (isingAssign Z) {a} = p.map (isingAssign Z) {a}
  rw [Measure.map_apply (isingAssign_continuous _).measurable (measurableSet_singleton _),
    Measure.map_apply (isingAssign_continuous _).measurable (measurableSet_singleton _)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h Z a).symm

theorem dlrScale_real (r : ℝ≥0) (p : Measure IsingOmega) (E : Set IsingOmega) :
    (r • p).real E = (r:ℝ) * p.real E := by
  rw [Measure.real_def,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.coe_toReal,Measure.real_def]

/-- Equality of measures on the entire exterior, including null events. -/
theorem dlrJoint_borel (hp : IsingDLR β J (measureLaw μ)) (h : DlrCover 1 X Y)
    {σ τ : Config Y 2} (hs : AgreeOff X σ τ) {E : Set IsingOmega} (he : MeasurableSet E) :
    dlrJoint μ X σ E =
      Real.exp (-β*(isingEnergy J Y σ - isingEnergy J Y τ)) * dlrJoint μ X τ E := by
  let r : ℝ≥0 := ⟨Real.exp (-β*(isingEnergy J Y σ - isingEnergy J Y τ)),(Real.exp_pos _).le⟩
  letI := dlrOuter_finite μ X σ
  letI := dlrOuter_finite μ X τ
  have houter : dlrOuter μ X σ = r • dlrOuter μ X τ := by
    apply dlrBorel_ext
    intro Z a
    rw [dlrScale_real,dlrOuter_real _ _ _ (spinCylinder_measurable Z a),
      dlrOuter_real _ _ _ (spinCylinder_measurable Z a)]
    exact dlrJoint_cylinder hp h hs Z a
  rw [← dlrOuter_real μ X σ he,houter,dlrScale_real,dlrOuter_real _ _ _ he]
  rfl

end StationaryStates.Common
