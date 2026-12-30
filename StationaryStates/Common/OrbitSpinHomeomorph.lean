import StationaryStates.Common.OrbitSpinSample

/-! Equivalence of the weak topology and the product topology on
consistent cylinder probabilities, including the invariant subspaces. -/
open MeasureTheory Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ENNReal

def spinLawHomeomorph : SpinMeasure ≃ₜ SpinLaw :=
  let f : SpinMeasure → SpinLaw := fun μ => ⟨measureLaw μ,measureLaw_probability μ⟩
  let e : SpinMeasure ≃ SpinLaw := Equiv.ofBijective f
    ⟨fun _ _ h => measureLaw_injective (congrArg Subtype.val h),fun p => by
      obtain ⟨μ,hμ⟩ := measureLaw_exists p.property
      exact ⟨μ,Subtype.ext hμ⟩⟩
  Continuous.homeoOfEquivCompactToT2 (f := e)
    (measureLaw_continuous.subtype_mk (fun μ => measureLaw_probability μ))

theorem spinLawHomeomorph_apply (μ : SpinMeasure) :
    (spinLawHomeomorph μ).val = measureLaw μ := rfl

theorem measureLaw_inverse (p : SpinLaw) :
    measureLaw (spinLawHomeomorph.symm p) = p.val :=
  congrArg Subtype.val (spinLawHomeomorph.apply_symm_apply p)

def spinTranslate (z : Fin 2 → ℤ) (η : IsingOmega) : IsingOmega := fun x => η (x+z)

theorem spinTranslate_continuous (z : Fin 2 → ℤ) : Continuous (spinTranslate z) :=
  continuous_pi fun x => continuous_apply (x+z)

def spinShift (z : Fin 2 → ℤ) (μ : SpinMeasure) : SpinMeasure :=
  μ.map (spinTranslate_continuous z).measurable.aemeasurable

theorem measureLaw_shift (z : Fin 2 → ℤ) (μ : SpinMeasure) :
    measureLaw (spinShift z μ) = lawShift z (measureLaw μ) := by
  funext Y σ
  have he : spinTranslate z ⁻¹' spinCylinderSet Y σ =
      spinCylinderSet (shiftRegion z Y) ((configPullback Y (-z) 2).symm σ) := by
    ext η
    change isingAssign Y (spinTranslate z η) = σ ↔ isingAssign (shiftRegion z Y) η = _
    rw [← Equiv.apply_eq_iff_eq (configPullback Y (-z) 2),Equiv.apply_symm_apply]
    have h : configPullback Y (-z) 2 (isingAssign (shiftRegion z Y) η) =
        isingAssign Y (spinTranslate z η) := by
      funext x
      change η (x.val - -z) = η (x.val + z)
      rw [sub_neg_eq_add]
    rw [h]
  unfold lawShift measureLaw spinShift
  rw [Measure.real,ProbabilityMeasure.map_apply' μ _ (spinCylinder_measurable Y σ),he]
  rfl

abbrev TISpinMeasure := {μ : SpinMeasure // ∀ z, spinShift z μ = μ}

theorem spinShift_invariant_iff (μ : SpinMeasure) :
    (∀ z, spinShift z μ = μ) ↔ (∀ z, lawShift z (measureLaw μ) = measureLaw μ) := by
  apply forall_congr'
  intro z
  rw [← measureLaw_shift,measureLaw_injective.eq_iff]

def tiSpinHomeomorph : TISpinMeasure ≃ₜ TIClassical where
  toFun μ := ⟨measureLaw μ.val,measureLaw_probability _,(spinShift_invariant_iff _).mp μ.property⟩
  invFun p := ⟨spinLawHomeomorph.symm ⟨p.val,p.property.1⟩,by
    rw [spinShift_invariant_iff,measureLaw_inverse]
    exact p.property.2⟩
  left_inv μ := Subtype.ext (spinLawHomeomorph.symm_apply_apply μ.val)
  right_inv p := Subtype.ext (measureLaw_inverse ⟨p.val,p.property.1⟩)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact measureLaw_continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact spinLawHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk (fun p : TIClassical => p.property.1))

theorem tiSpinHomeomorph_apply (μ : TISpinMeasure) :
    (tiSpinHomeomorph μ).val = measureLaw μ.val := rfl

end StationaryStates.Common
