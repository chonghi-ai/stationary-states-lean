import StationaryStates.Common.IsingCylinder
import StationaryStates.Common.ExtendOrbit

/-! Evaluation on arbitrary configurations, including the continuous
dependence on the configuration for quasi-local observables. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable (η : (Fin 2 → ℤ) → Fin 2)

def isingEntry (n : ℕ) : LocalObs (latticeBox 2 n) 2 →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A (isingAssign _ η) (isingAssign _ η)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem isingEntry_embed {X Y : Finset (Fin 2 → ℤ)} (h : X ⊆ Y) (A : LocalObs X 2) :
    regionEmbed h 2 A (isingAssign Y η) (isingAssign Y η) =
      A (isingAssign X η) (isingAssign X η) := by
  rw [regionEmbed_apply, if_pos (show AgreeOff X (isingAssign Y η) (isingAssign Y η)
    from fun _ _ => rfl)]
  rfl

theorem isingEntry_comp {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox 2 m) 2) :
    isingEntry η n (regionEmbed (latticeBox_mono h) 2 A) = isingEntry η m A :=
  isingEntry_embed η _ A

theorem isingEntry_bound (n : ℕ) (A : LocalObs (latticeBox 2 n) 2) :
    ‖isingEntry η n A‖ ≤ 1*‖A‖ := by
  rw [one_mul]
  exact coordinate_entry_bound A (isingAssign _ η) (isingAssign _ η)

def isingEval : QuasiLocal 2 2 →L[ℂ] ℂ :=
  boxFamilyExtend (quasiInclusion 2 2) quasiInclusion_norm quasiInclusion_comp
    (isingEntry η) (isingEntry_comp η) 1 (isingEntry_bound η)

theorem isingEval_bound : ‖isingEval η‖ ≤ 1 :=
  boxFamilyExtend_opNorm (quasiInclusion 2 2) quasiInclusion_norm quasiInclusion_comp
    (isingEntry η) (isingEntry_comp η) 1 (isingEntry_bound η) (quasiInclusion_dense 2 2) zero_le_one

theorem isingEval_box (n : ℕ) (A : LocalObs (latticeBox 2 n) 2) :
    isingEval η (quasiInclusion 2 2 n A) = A (isingAssign _ η) (isingAssign _ η) :=
  boxFamilyExtend_apply (quasiInclusion 2 2) quasiInclusion_norm quasiInclusion_comp
    (isingEntry η) (isingEntry_comp η) 1 (isingEntry_bound η)
      (quasiInclusion_dense 2 2) n A

theorem isingEval_region (Y : Finset (Fin 2 → ℤ)) (A : LocalObs Y 2) :
    isingEval η (regionToAmbient (quasiInclusion 2 2) Y A) =
      A (isingAssign _ η) (isingAssign _ η) := by
  obtain ⟨n,h⟩ := ambient_cover Y
  rw [regionToAmbient_eq _ quasiInclusion_comp h, isingEval_box, isingEntry_embed]

theorem isingEval_cylinder (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ) :
    isingEval η (isingCylinder Y f) = f (isingAssign Y η) := by
  rw [isingCylinder, isingEval_region, diagonal_apply_eq]

theorem isingEval_rate (β κ J : ℝ) (x : Fin 2 → ℤ) :
    isingEval η (isingLocalRate β κ J x) = (isingRate β κ (isingDelta J x η) : ℂ) := by
  rw [isingLocalRate, isingEval_cylinder, isingDelta_read _ _ _ (Finset.Subset.refl _)]

theorem isingAssign_continuous (Y : Finset (Fin 2 → ℤ)) : Continuous (isingAssign Y) :=
  continuous_pi fun x => continuous_apply x.val

theorem isingEval_continuous (A : QuasiLocal 2 2) :
    Continuous (fun η => isingEval η A) := by
  apply continuousOn_univ.mp
  refine denseBoxes_strongContinuousOn _ (quasiInclusion_dense 2 2) isingEval _
    (fun η _ => isingEval_bound η) ?_ A
  intro n B
  simp only [isingEval_box]
  exact ((continuous_of_discreteTopology (f := fun σ => B σ σ)).comp
    (isingAssign_continuous _)).continuousOn

end StationaryStates.Common
