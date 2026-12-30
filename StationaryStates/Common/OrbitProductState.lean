import StationaryStates.Common.OrbitState
import StationaryStates.Common.WeightedEntries

/-! A concrete translation-invariant state. In each box we take the
diagonal entry at the configuration with constant spin i. -/
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace StationaryStates.Common

variable {d q : ℕ} (i : Fin q)

def constantSpinEval (d : ℕ) (n : ℕ) : LocalObs (latticeBox d n) q →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A (fun _ => i) (fun _ => i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem constantSpin_embed {X Y : Finset (Fin d → ℤ)} (h : X ⊆ Y) (A : LocalObs X q) :
    regionEmbed h q A (fun _ => i) (fun _ => i) = A (fun _ => i) (fun _ => i) := by
  rw [regionEmbed_apply, if_pos (show AgreeOff X (fun _ : ↥Y => i) (fun _ => i)
    from fun _ _ => rfl)]
  rfl

theorem constantSpin_comp {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q) :
    constantSpinEval i d n (regionEmbed (latticeBox_mono h) q A) = constantSpinEval i d m A :=
  constantSpin_embed i _ A

theorem constantSpin_bound (d n : ℕ) (A : LocalObs (latticeBox d n) q) :
    ‖constantSpinEval i d n A‖ ≤ 1*‖A‖ := by
  rw [one_mul]
  exact coordinate_entry_bound A (fun _ => i) (fun _ => i)

variable [NeZero q]

def constantSpinState (d : ℕ) : QuasiLocal d q →L[ℂ] ℂ :=
  boxFamilyExtend (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp
    (constantSpinEval i d) (constantSpin_comp i) 1 (constantSpin_bound i d)

theorem constantSpin_box (n : ℕ) (A : LocalObs (latticeBox d n) q) :
    constantSpinState i d (quasiInclusion d q n A) = A (fun _ => i) (fun _ => i) :=
  boxFamilyExtend_apply (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp
    (constantSpinEval i d) (constantSpin_comp i) 1 (constantSpin_bound i d)
      (quasiInclusion_dense d q) n A

theorem constantSpin_region (Y : Finset (Fin d → ℤ)) (A : LocalObs Y q) :
    constantSpinState i d (regionToAmbient (quasiInclusion d q) Y A) =
      A (fun _ => i) (fun _ => i) := by
  obtain ⟨n,h⟩ := ambient_cover Y
  rw [regionToAmbient_eq _ quasiInclusion_comp h, constantSpin_box, constantSpin_embed]

end StationaryStates.Common
