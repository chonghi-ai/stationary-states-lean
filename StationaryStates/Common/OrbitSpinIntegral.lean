import StationaryStates.Common.OrbitSpinHomeomorph

/-! Integration of diagonal matrix entries on the full completion,
including equality with the previously constructed classical lift. -/
open MeasureTheory Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ENNReal

theorem isingEval_integrable (μ : SpinMeasure) (A : QuasiLocal 2 2) :
    Integrable (fun η => isingEval η A) (μ : Measure IsingOmega) :=
  (isingEval_continuous A).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def spinIntegral (μ : SpinMeasure) : QuasiLocal 2 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous {
    toFun := fun A => ∫ η, isingEval η A ∂μ
    map_add' := fun A B => by
      simp only [map_add]
      exact integral_add (isingEval_integrable μ A) (isingEval_integrable μ B)
    map_smul' := fun c A => by
      simp only [map_smul,RingHom.id_apply,integral_smul] } 1 (by
      intro A
      rw [one_mul]
      have hu (η : IsingOmega) : ‖isingEval η A‖ ≤ ‖A‖ :=
        ((isingEval η).le_of_opNorm_le (isingEval_bound η) A).trans_eq (one_mul _)
      simpa only [probReal_univ,mul_one] using
        norm_integral_le_of_norm_le_const (μ := (μ : Measure IsingOmega))
          (f := fun η => isingEval η A) (Eventually.of_forall hu))

theorem spinIntegral_represents (μ : SpinMeasure) : DlrRepresents (measureLaw μ) (spinIntegral μ) := by
  intro Y A
  change (∫ η, isingEval η (regionToAmbient (quasiInclusion 2 2) Y A) ∂μ) = _
  simp only [isingEval_region]
  simpa only [Complex.real_smul] using measureLaw_integral μ Y (fun σ => A σ σ)

theorem spinIntegral_state (μ : SpinMeasure) : QuasiState (spinIntegral μ) := by
  obtain ⟨ν,⟨hν,he⟩,_⟩ := (measureLaw_probability μ).lift
  rw [(spinIntegral_represents μ).unique he]
  exact hν

theorem spinIntegral_invariant_iff (μ : SpinMeasure) :
    QuasiInvariant (spinIntegral μ) ↔ ∀ z, spinShift z μ = μ :=
  ((spinIntegral_represents μ).invariant (spinIntegral_state μ)).trans (spinShift_invariant_iff μ).symm

theorem classicalLift_integral (μ : TISpinMeasure) (A : QuasiLocal 2 2) :
    classicalLift (tiSpinHomeomorph μ) A = ∫ η, isingSymbol A η ∂(μ.val : Measure IsingOmega) :=
  DFunLike.congr_fun ((classicalLift_represents (tiSpinHomeomorph μ)).unique
    (spinIntegral_represents μ.val)) A

end StationaryStates.Common
