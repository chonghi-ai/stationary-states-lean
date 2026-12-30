import StationaryStates.Common.ShiftStar

/-! Composition of translations, two-sided inverses, and isometry. -/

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

theorem regionToAmbient_of_entries (h : D = W) (A : LocalObs D q) (B : LocalObs W q)
    (he : ∀ σ τ : Config D q, A σ τ =
      B (fun y => σ ⟨y.val,h.symm.subset y.property⟩)
        (fun y => τ ⟨y.val,h.symm.subset y.property⟩)) :
    regionToAmbient ι D A = regionToAmbient ι W B := by
  subst W
  exact congrArg (regionToAmbient ι D) (Matrix.ext fun σ τ => he σ τ)

theorem shiftRegion_twice (v w : Fin d → ℤ) (D : Finset (Fin d → ℤ)) (A : LocalObs D q) :
    regionToAmbient ι (shiftRegion v (shiftRegion w D))
      (interactionTransport (shiftRegion w D) (-v) q (interactionTransport D (-w) q A)) =
    regionToAmbient ι (shiftRegion (v+w) D) (interactionTransport D (-(v+w)) q A) := by
  apply regionToAmbient_of_entries ι (shiftRegion_add v w D)
  intro σ τ
  rw [interactionTransport_apply, interactionTransport_apply, interactionTransport_apply]
  apply congrArg₂ A
  · funext i
    exact congrArg σ (Subtype.ext (by simp only [sub_neg_eq_add]; abel))
  · funext i
    exact congrArg τ (Subtype.ext (by simp only [sub_neg_eq_add]; abel))

theorem shiftRegion_id (D : Finset (Fin d → ℤ)) (A : LocalObs D q) :
    regionToAmbient ι (shiftRegion 0 D) (interactionTransport D (-0) q A) =
      regionToAmbient ι D A := by
  apply regionToAmbient_of_entries ι (shiftRegion_zero D)
  intro σ τ
  rw [interactionTransport_apply]
  apply congrArg₂ A
  · funext i
    exact congrArg σ (Subtype.ext (by simp))
  · funext i
    exact congrArg τ (Subtype.ext (by simp))

include hiso hcomp hdense

theorem latticeShift_zero (A : E) : latticeShift ι 0 A = A := by
  have h : latticeShift ι 0 = ContinuousLinearMap.id ℂ E := by
    apply denseBoxes_ext ι hdense
    intro n B
    rw [latticeShift_box ι hiso hcomp hdense, shiftRegion_id, regionToAmbient_box ι hcomp,
      ContinuousLinearMap.id_apply]
  rw [h, ContinuousLinearMap.id_apply]

theorem latticeShift_add (v w : Fin d → ℤ) (A : E) :
    latticeShift ι v (latticeShift ι w A) = latticeShift ι (v+w) A := by
  have h : (latticeShift ι v).comp (latticeShift ι w) = latticeShift ι (v+w) := by
    apply denseBoxes_ext ι hdense
    intro n B
    rw [ContinuousLinearMap.comp_apply, latticeShift_box ι hiso hcomp hdense w,
      latticeShift_region ι hiso hcomp hdense, shiftRegion_twice,
      latticeShift_box ι hiso hcomp hdense]
  exact DFunLike.congr_fun h A

theorem latticeShift_inverse (v : Fin d → ℤ) (A : E) :
    latticeShift ι (-v) (latticeShift ι v A) = A := by
  rw [latticeShift_add ι hiso hcomp hdense, neg_add_cancel, latticeShift_zero ι hiso hcomp hdense]

theorem latticeShift_norm (v : Fin d → ℤ) (A : E) : ‖latticeShift ι v A‖ = ‖A‖ := by
  have hn (w : Fin d → ℤ) (B : E) : ‖latticeShift ι w B‖ ≤ ‖B‖ := by
    simpa only [one_mul] using ContinuousLinearMap.le_of_opNorm_le _
      (latticeShift_norm_le ι hiso hcomp hdense w) B
  have h := hn (-v) (latticeShift ι v A)
  rw [latticeShift_inverse ι hiso hcomp hdense] at h
  exact le_antisymm (hn v A) h

end StationaryStates.Common
