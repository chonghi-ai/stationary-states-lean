import StationaryStates.Common.TpGElem

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

/-- The second stabilizer center viewed from a fixed edge. -/
def tpGOpp (t : Bool) (x : ToricSite) (j : Bool) : ToricSite :=
  if t then x + toricE j else x - toricE (!j)

theorem tpG_opp_tip (t : Bool) (x : ToricSite) (j : Bool) :
    tpGOpp t (toricTip t x j) j = x := by
  cases t <;> simp [tpGOpp,toricTip]

theorem tpG_tip_opp (t : Bool) (x : ToricSite) (j : Bool) :
    toricTip t (tpGOpp t x j) j = x := by
  cases t <;> simp [tpGOpp,toricTip]

theorem tpG_tip_ne (t : Bool) (x : ToricSite) (j : Bool) :
    toricTip t x j ≠ x := by
  intro he
  have h := toricLevel_tip t x j
  rw [he] at h
  cases t <;> simp at h

theorem tpG_edge_hit (t : Bool) (x : ToricSite) (j : Bool) {z : ToricSite}
    (hz : z = x ∨ z = toricTip t x j) :
    tpEdge z j (!t) * tpS (t,x) = -(tpS (t,x) * tpEdge z j (!t)) := by
  have hk : j ≠ !j := by cases j <;> decide
  have hc (y : ToricSite) := tpG_edge_disjoint (x := z) (y := y) (Or.inr hk) (!t) t
  have he : tpEdge z j (!t) * (tpEdge x j t * tpEdge (toricTip t x j) j t) =
      -((tpEdge x j t * tpEdge (toricTip t x j) j t) * tpEdge z j (!t)) := by
    rcases hz with rfl|rfl
    · have hd := tpG_edge_disjoint (j := j) (k := j) (Or.inl (tpG_tip_ne t z j).symm) (!t) t
      rw [← mul_assoc,tpG_edge_anti,neg_mul,mul_assoc,hd.eq,mul_assoc]
    · have hd := tpG_edge_disjoint (j := j) (k := j) (Or.inl (tpG_tip_ne t x j)) (!t) t
      rw [← mul_assoc,hd.eq,mul_assoc,tpG_edge_anti,mul_neg,mul_assoc]
  rw [tpG_star_order t x j,← mul_assoc,he,neg_mul,mul_assoc,
    ((hc x).mul_right (hc (toricTip t x (!j)))).eq,← mul_assoc _ _ (tpEdge z j (!t))]

theorem tpG_edge_clear (t : Bool) (x : ToricSite) (j : Bool) {i : TpIndex}
    (h : i ≠ (t,x)) (g : i ≠ (t,tpGOpp t x j)) :
    Commute (tpEdge x j (!t)) (tpS i) := by
  obtain ⟨c,y⟩ := i
  have hk : j ≠ !j := by cases j <;> decide
  have hc (z : ToricSite) := tpG_edge_disjoint (x := x) (y := z) (Or.inr hk) (!t) c
  rw [tpG_star_order c y j]
  refine Commute.mul_right ?_ ((hc _).mul_right (hc _))
  by_cases he : c = t
  · subst c
    have hy : x ≠ y := fun e => h (Prod.ext rfl e.symm)
    have ht : x ≠ toricTip t y j := by
      intro e
      apply g
      rw [e,tpG_opp_tip]
    exact (tpG_edge_disjoint (j := j) (k := j) (Or.inl hy) (!t) t).mul_right
      (tpG_edge_disjoint (Or.inl ht) (!t) t)
  · have hx : c = !t := by cases c <;> cases t <;> simp_all
    rw [hx]
    exact (tpG_edge_same ..).mul_right (tpG_edge_same ..)

theorem tpG_pair_edge (t : Bool) (x : ToricSite) (j : Bool) :
    TpPair (t,x) (t,tpGOpp t x j) (tpEdge x j (!t)) := by
  refine ⟨?_,⟨{x},_,rfl⟩,?_,tpG_edge_hit t x j (Or.inl rfl),
    tpG_edge_hit t _ j (Or.inr (tpG_tip_opp t x j).symm),fun _ => tpG_edge_clear t x j⟩
  · intro he
    have h : x = tpGOpp t x j := congrArg Prod.snd he
    exact tpG_tip_ne t (tpGOpp t x j) j ((tpG_tip_opp t x j).trans h)
  · rw [tpEdge,← map_mul,toricEdge_square,map_one]

/-- Every single-site Pauli flips a pair covered by the tested region. -/
theorem tpEdge_pair {D : Finset ToricSite} {K : Finset TpIndex} (hk : TpCover D K)
    {x : ToricSite} (hx : x ∈ D) (j b : Bool) :
    ∃ i ∈ K, ∃ k ∈ K, TpPair i k (tpEdge x j b) := by
  refine ⟨(!b,x),hk _ (Finset.not_disjoint_iff.mpr ⟨x,hx,toricSupport_center _ _⟩),
    (!b,tpGOpp (!b) x j),hk _ (Finset.not_disjoint_iff.mpr ⟨x,hx,?_⟩),?_⟩
  · have ht := toricSupport_tip (!b) (tpGOpp (!b) x j) j
    rw [tpG_tip_opp] at ht
    exact ht
  · simpa only [Bool.not_not] using tpG_pair_edge (!b) x j

end StationaryStates.Common

