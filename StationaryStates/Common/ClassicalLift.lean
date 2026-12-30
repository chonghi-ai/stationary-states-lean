import StationaryStates.Common.UcpDlrLift
import StationaryStates.Common.OrbitMeanDecay
import StationaryStates.Common.ClassicalWeak

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ν ω : QuasiLocal 2 2 →L[ℂ] ℂ} {p : DlrLaw}
    {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2}

def classicalLift (m : TIClassical) : QuasiLocal 2 2 →L[ℂ] ℂ :=
  Classical.choose m.property.1.lift

theorem classicalLift_state (m : TIClassical) : QuasiState (classicalLift m) :=
  (Classical.choose_spec m.property.1.lift).1.1

theorem classicalLift_represents (m : TIClassical) : DlrRepresents m.val (classicalLift m) :=
  (Classical.choose_spec m.property.1.lift).1.2

theorem classicalLift_invariant (m : TIClassical) : QuasiInvariant (classicalLift m) :=
  ((classicalLift_represents m).invariant (classicalLift_state m)).mpr m.property.2

theorem classicalLift_cylinder (m : TIClassical) :
    cylinderRead (StrongDual.toWeakDual (classicalLift m)) = m.val :=
  (cylinderRead_state (classicalLift_state m)).trans
    ((classicalLift_represents m).law (classicalLift_state m))

theorem classicalLift_injective : Function.Injective classicalLift := by
  intro m n h
  apply Subtype.ext
  rw [← classicalLift_cylinder m,h,classicalLift_cylinder]

theorem classicalLift_continuous_local (Y : Finset (Fin 2 → ℤ)) (A : LocalObs Y 2) :
    Continuous (fun m => classicalLift m (regionToAmbient (quasiInclusion 2 2) Y A)) := by
  simp only [fun m => classicalLift_represents m Y A]
  refine continuous_finset_sum _ (fun σ _ => ?_)
  exact (Complex.continuous_ofReal.comp ((continuous_apply σ).comp
    ((continuous_apply Y).comp (continuous_subtype_val (p:=fun p : DlrLaw => DlrProbability p ∧
      ∀ z, lawShift z p = p))))).mul continuous_const

end StationaryStates.Common
