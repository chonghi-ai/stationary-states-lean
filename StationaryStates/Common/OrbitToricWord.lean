import StationaryStates.Common.OrbitToricGeometry
import StationaryStates.Common.ShiftSites

/-! The four edge factors are grouped by orientation. Both products
are self-adjoint involutions, compatible with inclusion and translation. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {Y D : Finset ToricSite} {x y : ToricSite} {b c i j : Bool}

def toricPair (Y : Finset ToricSite) (b : Bool) (x : ToricSite) (j : Bool) : LocalObs Y 4 :=
  toricEdge Y x j b * toricEdge Y (toricTip b x j) j b

def toricWord (Y : Finset ToricSite) (b : Bool) (x : ToricSite) : LocalObs Y 4 :=
  toricPair Y b x false * toricPair Y b x true

theorem toricPair_commute (Y : Finset ToricSite) (x y : ToricSite)
    (h : i ≠ j ∨ b = c) : Commute (toricPair Y b x i) (toricPair Y c y j) := by
  have h' (u v : ToricSite) : Commute (toricEdge Y u i b) (toricEdge Y v j c) := by
    rcases h with hi|rfl
    · exact toricEdge_disjoint (Or.inr hi) Y b c
    · exact toricEdge_same Y u v i j b
  exact ((h' _ _).mul_right (h' _ _)).mul_left ((h' _ _).mul_right (h' _ _))

theorem toricProduct {A B : LocalObs Y 4} (hc : Commute A B)
    (ha : star A = A ∧ A * A = 1) (hb : star B = B ∧ B * B = 1) :
    star (A * B) = A * B ∧ (A * B) * (A * B) = 1 := by
  constructor
  · rw [star_mul,ha.1,hb.1,hc.eq]
  · rw [mul_assoc,← mul_assoc B,hc.symm.eq,mul_assoc A B B,hb.2,mul_one,ha.2]

theorem toricPair_involution (Y : Finset ToricSite) (b : Bool) (x : ToricSite) (i : Bool) :
    star (toricPair Y b x i) = toricPair Y b x i ∧
      toricPair Y b x i * toricPair Y b x i = 1 :=
  toricProduct (toricEdge_same Y _ _ _ _ _) ⟨toricEdge_star ..,toricEdge_square ..⟩
    ⟨toricEdge_star ..,toricEdge_square ..⟩

theorem toricWord_involution (Y : Finset ToricSite) (b : Bool) (x : ToricSite) :
    star (toricWord Y b x) = toricWord Y b x ∧ toricWord Y b x * toricWord Y b x = 1 :=
  toricProduct (toricPair_commute Y x x (Or.inr rfl))
    (toricPair_involution Y b x false) (toricPair_involution Y b x true)

theorem toricEdge_embed (h : Y ⊆ D) (hx : x ∈ Y) (j b : Bool) :
    regionEmbed h 4 (toricEdge Y x j b) = toricEdge D x j b := by
  unfold toricEdge
  rw [dif_pos hx,dif_pos (h hx),regionEmbed_trans]

theorem toricWord_embed (h : Y ⊆ D) (hx : toricSupport b x ⊆ Y) :
    regionEmbed h 4 (toricWord Y b x) = toricWord D b x := by
  simp only [toricWord,toricPair,map_mul,toricEdge_embed h (hx (toricSupport_center b x)),
    toricEdge_embed h (hx (toricSupport_tip b x true)),
    toricEdge_embed h (hx (toricSupport_tip b x false))]

theorem toricEdge_shift (v : ToricSite) (Y : Finset ToricSite) (x : ToricSite) (j b : Bool) :
    interactionTransport Y (-v) 4 (toricEdge Y x j b) = toricEdge (shiftRegion v Y) (x+v) j b := by
  have he : x+v ∈ shiftRegion v Y ↔ x ∈ Y := by rw [shiftRegion_mem,add_sub_cancel_right]
  unfold toricEdge
  by_cases hx : x ∈ Y
  · rw [dif_pos hx,dif_pos (he.mpr hx),shiftRegion_embed]
    have h : shiftRegion v {x} = {x+v} := by
      rw [shiftRegion,Finset.image_singleton,sub_neg_eq_add]
    apply regionEmbed_of_entries h
    intro σ τ
    change toricQubit j (toricPauli b) _ _ = toricQubit j (toricPauli b) _ _
    apply congrArg₂ (toricQubit j (toricPauli b))
    · exact congrArg σ (Subtype.ext (by simp))
    · exact congrArg τ (Subtype.ext (by simp))
  · rw [dif_neg hx,dif_neg (mt he.mp hx),map_one]

theorem toricWord_shift (v : ToricSite) (Y : Finset ToricSite) (b : Bool) (x : ToricSite) :
    interactionTransport Y (-v) 4 (toricWord Y b x) = toricWord (shiftRegion v Y) b (x+v) := by
  simp only [toricWord,toricPair,map_mul,toricEdge_shift,toricTip_shift]

end StationaryStates.Common
