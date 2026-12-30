import StationaryStates.Common.ShiftEmbed

/-! B Corollary 2.4. Each site contains two qubits. False and true
select the horizontal and vertical edge, respectively. A second Boolean
selects X (true) or Z (false). -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

abbrev ToricSite := Fin 2 → ℤ

def toricPauli (b : Bool) : Obs (Fin 2) :=
  if b then spinFlip else Matrix.of fun i j => if i = j then if i = 0 then 1 else -1 else 0

theorem toricPauli_star (b : Bool) : star (toricPauli b) = toricPauli b := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [toricPauli,spinFlip,Matrix.star_apply]

theorem toricPauli_square (b : Bool) : toricPauli b * toricPauli b = 1 := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [toricPauli,spinFlip,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]

theorem toricPauli_anti :
    toricPauli true * toricPauli false = -(toricPauli false * toricPauli true) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [toricPauli,spinFlip,Matrix.mul_apply,Fin.sum_univ_succ]

def toricCoords : Fin 4 ≃ Fin 2 × Fin 2 := (show Fin 2 × Fin 2 ≃ Fin (2*2) from finProdFinEquiv).symm

def toricQubit (j : Bool) : Obs (Fin 2) →⋆ₐ[ℂ] Obs (Fin 4) :=
  StarAlgHom.comp (fromCoords toricCoords)
    (if j then rightEmbed (Fin 2) (Fin 2) else leftEmbed (Fin 2) (Fin 2))

theorem toricQubit_commute {i j : Bool} (h : i ≠ j) (A B : Obs (Fin 2)) :
    Commute (toricQubit i A) (toricQubit j B) := by
  cases i <;> cases j
  · exact (h rfl).elim
  · exact (left_right_commute _ _ A B).map (fromCoords toricCoords)
  · exact ((left_right_commute _ _ B A).map (fromCoords toricCoords)).symm
  · exact (h rfl).elim

def toricEdge (Y : Finset ToricSite) (x : ToricSite) (j b : Bool) : LocalObs Y 4 :=
  if h : x ∈ Y then regionEmbed (Finset.singleton_subset_iff.mpr h) 4
    (singleAlgebra x 4 (toricQubit j (toricPauli b))) else 1

variable {Y D : Finset ToricSite} {x y : ToricSite} {i j : Bool}

theorem toricEdge_star (Y : Finset ToricSite) (x : ToricSite) (j b : Bool) :
    star (toricEdge Y x j b) = toricEdge Y x j b := by
  unfold toricEdge
  split
  · rw [← map_star,← map_star,← map_star,toricPauli_star]
  · exact star_one _

theorem toricEdge_square (Y : Finset ToricSite) (x : ToricSite) (j b : Bool) :
    toricEdge Y x j b * toricEdge Y x j b = 1 := by
  unfold toricEdge
  split
  · rw [← map_mul,← map_mul,← map_mul,toricPauli_square,map_one,map_one,map_one]
  · exact one_mul _

theorem toricEdge_disjoint (h : x ≠ y ∨ i ≠ j) (Y : Finset ToricSite) (b c : Bool) :
    Commute (toricEdge Y x i b) (toricEdge Y y j c) := by
  unfold toricEdge
  split
  · split
    · by_cases he : x = y
      · subst y
        exact ((toricQubit_commute (h.resolve_left (not_not.mpr rfl)) _ _).map
          (singleAlgebra x 4)).map _
      · exact regionEmbed_commute _ _ (by simpa using he) _ _
    · exact Commute.one_right _
  · exact Commute.one_left _

theorem toricEdge_same (Y : Finset ToricSite) (x y : ToricSite) (i j b : Bool) :
    Commute (toricEdge Y x i b) (toricEdge Y y j b) := by
  by_cases h : x = y ∧ i = j
  · obtain ⟨rfl,rfl⟩ := h
    exact Commute.refl _
  · exact toricEdge_disjoint (not_and_or.mp h) Y b b

theorem toricEdge_anti (hx : x ∈ Y) (i : Bool) :
    toricEdge Y x i true * toricEdge Y x i false =
      -(toricEdge Y x i false * toricEdge Y x i true) := by
  unfold toricEdge
  rw [dif_pos hx,dif_pos hx,← map_mul,← map_mul,← map_mul,toricPauli_anti,
    map_neg,map_mul,map_neg,map_mul,map_neg,map_mul]

end StationaryStates.Common
