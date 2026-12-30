import StationaryStates.Common.TpBase

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

/-- Represent a single edge on any larger finite region. -/
theorem tpG_edge_expand {D : Finset ToricSite} {x : ToricSite} (hx : x ∈ D) (j b : Bool) :
    tpEdge x j b = regionToAmbient (quasiInclusion 2 4) D (toricEdge D x j b) := by
  unfold tpEdge
  rw [← regionToAmbient_comp _ quasiInclusion_comp (Finset.singleton_subset_iff.mpr hx),
    toricEdge_embed _ (Finset.mem_singleton_self x)]

theorem tpG_edge_same (x y : ToricSite) (j k b : Bool) :
    Commute (tpEdge x j b) (tpEdge y k b) := by
  let D : Finset ToricSite := {x,y}
  rw [tpG_edge_expand (show x ∈ D by simp [D]),tpG_edge_expand (show y ∈ D by simp [D])]
  exact (toricEdge_same D x y j k b).map _

theorem tpG_edge_disjoint {x y : ToricSite} {j k : Bool} (h : x ≠ y ∨ j ≠ k) (b c : Bool) :
    Commute (tpEdge x j b) (tpEdge y k c) := by
  let D : Finset ToricSite := {x,y}
  rw [tpG_edge_expand (show x ∈ D by simp [D]),tpG_edge_expand (show y ∈ D by simp [D])]
  exact (toricEdge_disjoint h D b c).map _

theorem tpG_edge_anti (x : ToricSite) (j c : Bool) :
    tpEdge x j (!c) * tpEdge x j c = -(tpEdge x j c * tpEdge x j (!c)) := by
  have h : tpEdge x j true * tpEdge x j false = -(tpEdge x j false * tpEdge x j true) := by
    unfold tpEdge
    rw [← map_mul,toricEdge_anti (Finset.mem_singleton_self x), map_neg, map_mul]
  cases c
  · exact h
  · exact (neg_eq_iff_eq_neg.mp h.symm)

theorem tpG_edge_off {D : Finset ToricSite} {x : ToricSite} (hx : x ∉ D) (j b : Bool)
    {A : TpAlg} (ha : tpLocal D A) : Commute (tpEdge x j b) A := by
  obtain ⟨a,rfl⟩ := ha
  let Y := insert x D
  have h : {x} ⊆ Y := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have g : D ⊆ Y := Finset.subset_insert _ _
  unfold tpEdge
  rw [← regionToAmbient_comp _ quasiInclusion_comp h,
    ← regionToAmbient_comp _ quasiInclusion_comp g a]
  exact (regionEmbed_commute h g (by simpa using hx) _ _).map _

/-- The edge with the chosen orientation is in the first pair. -/
theorem tpG_star_order (t : Bool) (x : ToricSite) (j : Bool) :
    tpS (t,x) =
      (tpEdge x j t * tpEdge (toricTip t x j) j t) *
        (tpEdge x (!j) t * tpEdge (toricTip t x (!j)) (!j) t) := by
  let D := toricSupport t x
  have h (k : Bool) : tpEdge x k t * tpEdge (toricTip t x k) k t =
      regionToAmbient (quasiInclusion 2 4) D (toricPair D t x k) := by
    rw [tpG_edge_expand (toricSupport_center t x),tpG_edge_expand (toricSupport_tip t x k),
      toricPair,map_mul]
  rw [h,h,← map_mul]
  change regionToAmbient (quasiInclusion 2 4) D (toricPair D t x false * toricPair D t x true) = _
  cases j
  · rfl
  · exact congrArg (regionToAmbient (quasiInclusion 2 4) D)
      (toricPair_commute D x x (Or.inl (by decide : false ≠ true)) (b := t) (c := t)).eq

end StationaryStates.Common

