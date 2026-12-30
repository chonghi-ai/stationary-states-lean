import StationaryStates.Common.IsingSpins

/-! Nearest neighbours in the square lattice, counted in the ℓ¹
metric. Every such bond lies in the radius-one lattice box. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

open scoped Classical

def isingAdjacent (x y : Fin 2 → ℤ) : Prop := |y 0-x 0| + |y 1-x 1| = 1

def isingNeighbors (x : Fin 2 → ℤ) :=
  (latticeBall 1 x).filter (isingAdjacent x)

def isingBond (Z : Finset (Fin 2 → ℤ)) : Prop :=
  ∃ x y, isingAdjacent x y ∧ Z = {x,y}

variable {x y : Fin 2 → ℤ}

theorem isingAdjacent.symm (h : isingAdjacent x y) : isingAdjacent y x := by
  simpa only [isingAdjacent, abs_sub_comm (x 0), abs_sub_comm (x 1)] using h

theorem isingAdjacent.ne (h : isingAdjacent x y) : x ≠ y := by
  rintro rfl
  simp [isingAdjacent] at h

theorem isingAdjacent.ball (h : isingAdjacent x y) : y ∈ latticeBall 1 x := by
  rw [mem_latticeBall_iff_coord]
  unfold isingAdjacent at h
  have h₀ := abs_le.mp ((le_add_of_nonneg_right (abs_nonneg _)).trans_eq h :
    |y 0-x 0| ≤ (1:ℤ))
  have h₁ := abs_le.mp ((le_add_of_nonneg_left (abs_nonneg _)).trans_eq h :
    |y 1-x 1| ≤ (1:ℤ))
  intro i
  fin_cases i <;> norm_num <;> omega

theorem isingAdjacent.shift (h : isingAdjacent x y) (v : Fin 2 → ℤ) :
    isingAdjacent (x-v) (y-v) := by
  simpa only [isingAdjacent, Pi.sub_apply, sub_sub_sub_cancel_right] using h

theorem isingNeighbors_mem : y ∈ isingNeighbors x ↔ isingAdjacent x y :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨h.ball, h⟩⟩

theorem isingBond_incident {Z : Finset (Fin 2 → ℤ)} (h : isingBond Z) (hx : x ∈ Z) :
    ∃ y, isingAdjacent x y ∧ Z = {x,y} := by
  obtain ⟨u,v,huv,rfl⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨v,huv,rfl⟩
  · exact ⟨u,huv.symm,Finset.pair_comm _ _⟩

theorem isingBond_translate (Z : Finset (Fin 2 → ℤ)) (v : Fin 2 → ℤ) :
    isingBond (Z.image (fun y => y-v)) ↔ isingBond Z := by
  have hf (D : Finset (Fin 2 → ℤ)) (w : Fin 2 → ℤ) (h : isingBond D) :
      isingBond (D.image (fun y => y-w)) := by
    obtain ⟨u,z,huz,rfl⟩ := h
    exact ⟨_,_,huz.shift w,by simp⟩
  refine ⟨fun h => ?_,hf Z v⟩
  simpa only [Finset.image_image, Function.comp_def, sub_neg_eq_add, sub_add_cancel, Finset.image_id'] using
    hf _ (-v) h

end StationaryStates.Common
