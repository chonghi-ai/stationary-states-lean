import StationaryStates.Common.ShiftEmbed
import StationaryStates.Common.RegionToAmbient
import StationaryStates.Common.ExtendBound

/-! The spin-preserving lattice shift extended to the full algebra. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {d q : ℕ} {D W Z : Finset (Fin d → ℤ)} {v w x : Fin d → ℤ}

variable {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n : ℕ, Set.range (ι n)))

def shiftStage (v : Fin d → ℤ) (n : ℕ) : LocalObs (latticeBox d n) q →L[ℂ] E :=
  ((regionToAmbient ι (shiftRegion v (latticeBox d n))).toAlgHom.toLinearMap.comp
    (interactionTransport (latticeBox d n) (-v) q).toAlgEquiv.toLinearEquiv.toLinearMap).toContinuousLinearMap

theorem shiftStage_apply (v : Fin d → ℤ) (n : ℕ) (A : LocalObs (latticeBox d n) q) :
    shiftStage ι v n A = regionToAmbient ι (shiftRegion v (latticeBox d n))
      (interactionTransport (latticeBox d n) (-v) q A) := rfl

include hcomp in
theorem shiftStage_compat (v : Fin d → ℤ) {m n : ℕ} (h : m ≤ n)
    (A : LocalObs (latticeBox d m) q) :
    shiftStage ι v n (regionEmbed (latticeBox_mono h) q A) = shiftStage ι v m A := by
  rw [shiftStage_apply, shiftStage_apply, shiftRegion_embed, regionToAmbient_comp ι hcomp]

theorem shiftStage_bound (v : Fin d → ℤ) (n : ℕ) (A : LocalObs (latticeBox d n) q) :
    ‖shiftStage ι v n A‖ ≤ 1 * ‖A‖ := by
  letI : CStarAlgebra (LocalObs ((latticeBox d n).image (fun z => z - (-v))) q) := {}
  rw [one_mul, shiftStage_apply]
  exact (NonUnitalStarAlgHom.norm_apply_le (regionToAmbient ι (shiftRegion v (latticeBox d n)))
    (interactionTransport (latticeBox d n) (-v) q A)).trans_eq
    (shiftTransport_norm v (latticeBox d n) A)

def latticeShift (v : Fin d → ℤ) : E →L[ℂ] E := by
  classical
  exact if h : ∃ F : E →L[ℂ] E, ∀ n A, F (ι n A) = shiftStage ι v n A then h.choose else 0

include hiso hcomp hdense

theorem latticeShift_box (v : Fin d → ℤ) (n : ℕ) (A : LocalObs (latticeBox d n) q) :
    latticeShift ι v (ι n A) = regionToAmbient ι (shiftRegion v (latticeBox d n))
      (interactionTransport (latticeBox d n) (-v) q A) := by
  have h : ∃ F : E →L[ℂ] E, ∀ n A, F (ι n A) = shiftStage ι v n A :=
    ⟨_,boxFamilyExtend_apply ι hiso hcomp (shiftStage ι v)
      (shiftStage_compat ι hcomp v) 1 (shiftStage_bound ι v) hdense⟩
  rw [latticeShift, dif_pos h]
  exact h.choose_spec n A

theorem latticeShift_norm_le (v : Fin d → ℤ) : ‖latticeShift ι v‖ ≤ 1 := by
  have h := boxFamilyExtend_unique ι hiso hcomp (shiftStage ι v)
    (shiftStage_compat ι hcomp v) 1 (shiftStage_bound ι v) hdense
    (latticeShift ι v) (latticeShift_box ι hiso hcomp hdense v)
  rw [h]
  exact boxFamilyExtend_opNorm ι hiso hcomp _ _ _ _ hdense zero_le_one

theorem latticeShift_region (v : Fin d → ℤ) (D : Finset (Fin d → ℤ)) (A : LocalObs D q) :
    latticeShift ι v (regionToAmbient ι D A) =
      regionToAmbient ι (shiftRegion v D) (interactionTransport D (-v) q A) := by
  obtain ⟨n,hD⟩ := ambient_cover D
  rw [regionToAmbient_eq ι hcomp hD, latticeShift_box ι hiso hcomp hdense, shiftRegion_embed,
    regionToAmbient_comp ι hcomp]

end StationaryStates.Common
