import StationaryStates.Common.TpGPair

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

/-- Strict progress in this size prevents a return to either endpoint. -/
def tpGSize (x : ToricSite) : ℕ := (x 0).natAbs + (x 1).natAbs

theorem tpG_box {N : ℕ} {x : ToricSite} :
    x ∈ latticeBox 2 N ↔ -(N : ℤ) ≤ x 0 ∧ x 0 ≤ N ∧ -(N : ℤ) ≤ x 1 ∧ x 1 ≤ N := by
  simp only [latticeBox,mem_latticeBall_iff_coord,Pi.zero_apply,zero_sub,zero_add]
  refine ⟨fun h => ⟨(h 0).1,(h 0).2,h 1⟩,fun h a => ?_⟩
  fin_cases a
  · exact ⟨h.1,h.2.1⟩
  · exact h.2.2

theorem tpG_out_tip {N : ℕ} {x : ToricSite} {t j : Bool}
    (hx : x ∈ latticeBox 2 N) (ht : toricTip t x j ∉ latticeBox 2 N) :
    tpGSize x < tpGSize (toricTip t x j) := by
  rw [tpG_box] at hx
  rw [tpG_box] at ht
  cases t <;> cases j <;> simp [tpGSize,toricTip,toricE] at ht ⊢ <;> omega

/-- From an exterior center one may continue horizontally away from the origin. -/
theorem tpG_horizontal {N : ℕ} {x : ToricSite} (hx : x ∉ latticeBox 2 N) (t : Bool) :
    (toricTip t x (!t) ∉ latticeBox 2 N ∧ tpGSize x < tpGSize (toricTip t x (!t))) ∨
      (tpGOpp t x (!t) ∉ latticeBox 2 N ∧ tpGSize x < tpGSize (tpGOpp t x (!t))) := by
  rw [tpG_box] at hx
  cases t <;> simp [tpG_box,tpGSize,toricTip,tpGOpp,toricE,Matrix.vecHead,Matrix.vecTail] <;> omega

theorem tpG_pair_tip (t : Bool) (x : ToricSite) (j : Bool) :
    TpPair (t,x) (t,toricTip t x j) (tpEdge (toricTip t x j) j (!t)) := by
  have h := tpG_pair_edge t (toricTip t x j) j
  rw [tpG_opp_tip] at h
  obtain ⟨hn,hl,hs,ha,hb,hc⟩ := h
  exact ⟨hn.symm,hl,hs,hb,ha,fun k hk he => hc k he hk⟩

/-- A stabilizer meeting the exterior can be connected to a farther exterior center. -/
theorem tpG_next {N : ℕ} {t : Bool} {x : ToricSite}
    (ho : ¬toricSupport t x ⊆ latticeBox 2 N) :
    ∃ (y z : ToricSite) (j : Bool), tpGSize x < tpGSize y ∧
      y ∉ latticeBox 2 N ∧ z ∉ latticeBox 2 N ∧ TpPair (t,x) (t,y) (tpEdge z j (!t)) := by
  by_cases hx : x ∈ latticeBox 2 N
  · have ht : ∃ j, toricTip t x j ∉ latticeBox 2 N := by
      by_contra! he
      apply ho
      intro y hy
      simp only [toricSupport, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl
      · exact hx
      · exact he _
      · exact he _
    obtain ⟨j,hj⟩ := ht
    exact ⟨_,_,j,tpG_out_tip hx hj,hj,hj,tpG_pair_tip t x j⟩
  · rcases tpG_horizontal hx t with ⟨hy,hs⟩|⟨hy,hs⟩
    · exact ⟨_,_,_,hs,hy,hy,tpG_pair_tip t x (!t)⟩
    · exact ⟨_,_,_,hs,hy,hx,tpG_pair_edge t x (!t)⟩

end StationaryStates.Common

