import StationaryStates.Common.OrbitSpinIntegral
import StationaryStates.Common.ClassicalContinuity

/-! The law of a state's diagonal restriction and the induced law
of the trajectory. The expectation identity holds on the norm closure
of the cylinder algebra. -/
open MeasureTheory Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ENNReal

variable {ν : QuasiLocal 2 2 →L[ℂ] ℂ}

theorem measureLaw_inducing : IsInducing measureLaw :=
  IsInducing.subtypeVal.comp spinLawHomeomorph.isInducing

def spinRestriction (hν : QuasiState ν) : SpinMeasure :=
  spinLawHomeomorph.symm ⟨dlrLawOf hν,dlrLawOf_probability hν⟩

theorem spinRestriction_law (hν : QuasiState ν) :
    measureLaw (spinRestriction hν) = dlrLawOf hν :=
  measureLaw_inverse ⟨dlrLawOf hν,dlrLawOf_probability hν⟩

theorem spinRestriction_integral (hν : QuasiState ν) {A : QuasiLocal 2 2}
    (hA : A ∈ isingDiagonal) :
    ν A = ∫ η, isingSymbol A η ∂(spinRestriction hν : Measure IsingOmega) := by
  let μ := spinRestriction hν
  refine closure_minimal (t := {B | ν B = spinIntegral μ B}) ?_
    (isClosed_eq ν.continuous (spinIntegral μ).continuous) hA
  rintro B ⟨Y,f,rfl⟩
  change ν (isingCylinder Y f) = spinIntegral μ (isingCylinder Y f)
  rw [isingCylinder,(spinIntegral_represents μ) Y,← hν.density_pair,spinRestriction_law hν]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_diagonal,Matrix.diagonal_apply_eq,
    dlrLawOf_diag hν]

theorem spinIntegral_restrict (μ : SpinMeasure) :
    spinRestriction (spinIntegral_state μ) = μ := by
  apply measureLaw_injective
  rw [spinRestriction_law,(spinIntegral_represents μ).law (spinIntegral_state μ)]

theorem classicalLift_spinIntegral (μ : TISpinMeasure) :
    classicalLift (tiSpinHomeomorph μ) = spinIntegral μ.val :=
  (classicalLift_represents (tiSpinHomeomorph μ)).unique (spinIntegral_represents μ.val)

variable {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2} {T : FiniteSystem 2 2}
    (hp : QuasiDynamics T P) (μ : TISpinMeasure)

def spinMeasureOrbit (hp : QuasiDynamics T P) (μ : TISpinMeasure) (t : ℝ) : SpinMeasure :=
  spinRestriction ((spinIntegral_state μ.val).evolve hp (le_max_left 0 t))

theorem spinMeasureOrbit_integral {t : ℝ} (ht : 0 ≤ t)
    {A : QuasiLocal 2 2} (hA : A ∈ isingDiagonal) :
    spinIntegral μ.val (P t A) = ∫ η, isingSymbol A η ∂(spinMeasureOrbit hp μ t : Measure IsingOmega) := by
  have h := spinRestriction_integral ((spinIntegral_state μ.val).evolve hp (le_max_left 0 t)) hA
  conv_lhs at h => rw [ContinuousLinearMap.comp_apply,max_eq_right ht]
  exact h

theorem spinMeasureOrbit_law {t : ℝ} (ht : 0 ≤ t) :
    measureLaw (spinMeasureOrbit hp μ t) = spinLaw P (tiSpinHomeomorph μ) t := by
  rw [spinMeasureOrbit,spinRestriction_law,← cylinderRead_state,spinLaw,
    Function.comp_apply,quasiWeakOrbit,classicalLift_spinIntegral,max_eq_right ht]

theorem spinMeasureOrbit_zero : spinMeasureOrbit hp μ 0 = μ.val := by
  apply measureLaw_injective
  rw [spinMeasureOrbit_law hp μ le_rfl,spinLaw,Function.comp_apply,quasiWeakOrbit,hp.2.2.1]
  exact classicalLift_cylinder _

end StationaryStates.Common
