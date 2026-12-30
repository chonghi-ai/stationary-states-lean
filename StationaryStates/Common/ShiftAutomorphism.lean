import StationaryStates.Common.ShiftGroup

/-! The translation action as star algebra automorphisms, with inverse shift by the negative vector. -/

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

def shiftAutomorphism (v : Fin d → ℤ) : E ≃⋆ₐ[ℂ] E where
  toFun := latticeShift ι v
  invFun := latticeShift ι (-v)
  left_inv := latticeShift_inverse ι hiso hcomp hdense v
  right_inv := by
    intro A
    rw [latticeShift_add ι hiso hcomp hdense, add_neg_cancel, latticeShift_zero ι hiso hcomp hdense]
  map_mul' := latticeShift_mul ι hiso hcomp hdense v
  map_add' := map_add (latticeShift ι v)
  map_smul' := map_smul (latticeShift ι v)
  map_star' := latticeShift_star ι hiso hcomp hdense v

theorem shiftAutomorphism_apply (v : Fin d → ℤ) (A : E) :
    shiftAutomorphism ι hiso hcomp hdense v A = latticeShift ι v A := rfl

theorem shiftAutomorphism_inverse (v : Fin d → ℤ) :
    (shiftAutomorphism ι hiso hcomp hdense v).symm =
      shiftAutomorphism ι hiso hcomp hdense (-v) := by
  ext A
  rfl

theorem shiftAutomorphism_trans (v w : Fin d → ℤ) :
    (shiftAutomorphism ι hiso hcomp hdense w).trans (shiftAutomorphism ι hiso hcomp hdense v) =
      shiftAutomorphism ι hiso hcomp hdense (v+w) := by
  ext A
  exact latticeShift_add ι hiso hcomp hdense v w A

end StationaryStates.Common
