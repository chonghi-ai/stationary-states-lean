import StationaryStates.Batch52

/-! Translation of finite lattice regions, including the net index and Hamiltonian term sets. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {d q : ℕ} {D W Z : Finset (Fin d → ℤ)} {v w x : Fin d → ℤ}

/-- Translate by addition of v, written for the existing pullback convention. -/
def shiftRegion (v : Fin d → ℤ) (D : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  D.image fun y => y - (-v)

theorem shiftRegion_mem (v : Fin d → ℤ) (D : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    x ∈ shiftRegion v D ↔ x - v ∈ D := by
  rw [shiftRegion, Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [sub_neg_eq_add, add_sub_cancel_right] using hy
  · exact fun hx => ⟨x-v,hx,by rw [sub_neg_eq_add, sub_add_cancel]⟩

theorem shiftRegion_add_mem (v : Fin d → ℤ) (hx : x ∈ D) :
    x + v ∈ shiftRegion v D := by
  rwa [shiftRegion_mem, add_sub_cancel_right]

theorem shiftRegion_mono (v : Fin d → ℤ) (h : D ⊆ W) :
    shiftRegion v D ⊆ shiftRegion v W :=
  Finset.image_subset_image h

theorem shiftRegion_zero (D : Finset (Fin d → ℤ)) : shiftRegion 0 D = D := by
  ext x
  rw [shiftRegion_mem, sub_zero]

theorem shiftRegion_add (v w : Fin d → ℤ) (D : Finset (Fin d → ℤ)) :
    shiftRegion v (shiftRegion w D) = shiftRegion (v+w) D := by
  ext x
  simp only [shiftRegion_mem, sub_add_eq_sub_sub]

theorem shiftRegion_inv (v : Fin d → ℤ) (D : Finset (Fin d → ℤ)) :
    shiftRegion (-v) (shiftRegion v D) = D := by
  rw [shiftRegion_add, neg_add_cancel, shiftRegion_zero]

theorem shiftRegion_recover (v : Fin d → ℤ) (D : Finset (Fin d → ℤ)) :
    shiftRegion v (shiftRegion (-v) D) = D := by
  rw [shiftRegion_add, add_neg_cancel, shiftRegion_zero]

theorem shiftRegion_cofinal (v : Fin d → ℤ) :
    Tendsto (shiftRegion v) atTop atTop := by
  apply tendsto_atTop.mpr
  intro D
  filter_upwards [eventually_ge_atTop (shiftRegion (-v) D)] with W hW
  exact (shiftRegion_recover v D).symm.subset.trans (shiftRegion_mono v hW)

def shiftSubsets (v : Fin d → ℤ) (D : Finset (Fin d → ℤ)) :
    ↥D.powerset ≃ ↥(shiftRegion v D).powerset where
  toFun Y := ⟨shiftRegion v Y.val,
    Finset.mem_powerset.mpr (shiftRegion_mono v (Finset.mem_powerset.mp Y.property))⟩
  invFun Z := ⟨shiftRegion (-v) Z.val,
    Finset.mem_powerset.mpr ((shiftRegion_mono (-v) (Finset.mem_powerset.mp Z.property)).trans
      (shiftRegion_inv v D).subset)⟩
  left_inv Y := Subtype.ext (shiftRegion_inv v Y.val)
  right_inv Z := Subtype.ext (shiftRegion_recover v Z.val)

end StationaryStates.Common
