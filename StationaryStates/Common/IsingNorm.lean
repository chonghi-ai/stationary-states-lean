import StationaryStates.Common.IsingEval

/-! The exact sup norm on the closure of cylinder observables. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

def isingSymbol : QuasiLocal 2 2 →L[ℂ] C((Fin 2 → ℤ) → Fin 2, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun A => ⟨fun η => isingEval η A, isingEval_continuous A⟩
      map_add' := fun A B => ContinuousMap.ext (fun η => (isingEval η).map_add A B)
      map_smul' := fun c A => ContinuousMap.ext (fun η => (isingEval η).map_smul c A) } 1
    (fun A => (ContinuousMap.norm_le _ (by simp)).mpr
      fun η => (isingEval η).le_of_opNorm_le (isingEval_bound η) A)

theorem isingSymbol_apply (A : QuasiLocal 2 2) (η : (Fin 2 → ℤ) → Fin 2) :
    isingSymbol A η = isingEval η A := rfl

theorem isingSymbol_le (A : QuasiLocal 2 2) : ‖isingSymbol A‖ ≤ ‖A‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun η => ?_
  rw [isingSymbol_apply]
  simpa only [one_mul] using (isingEval η).le_of_opNorm_le (isingEval_bound η) A

theorem isingSymbol_norm {A : QuasiLocal 2 2} (hA : A ∈ isingDiagonal) :
    ‖isingSymbol A‖ = ‖A‖ := by
  refine closure_minimal (t := {B | ‖isingSymbol B‖ = ‖B‖}) ?_
    (isClosed_eq isingSymbol.continuous.norm continuous_norm) hA
  rintro _ ⟨Y,f,rfl⟩
  refine le_antisymm (isingSymbol_le _) ?_
  rw [isingCylinder_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun σ => ?_
  simpa only [isingSymbol_apply, isingEval_cylinder, isingAssign_read] using
    (isingSymbol (isingCylinder Y f)).norm_coe_le_norm (isingRead σ)

theorem isingEval_norm {A : QuasiLocal 2 2} (hA : A ∈ isingDiagonal) :
    ‖A‖ = ⨆ η, ‖isingEval η A‖ :=
  (isingSymbol_norm hA).symm.trans (isingSymbol A).norm_eq_iSup_norm

end StationaryStates.Common
