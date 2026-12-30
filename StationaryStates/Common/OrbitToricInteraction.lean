import StationaryStates.Common.OrbitToricParity

/-! B Corollary 2.4. The specified interaction on finite regions of
the square lattice and its four structural hypotheses. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open scoped Classical

def ToricShape (Y : Finset ToricSite) : Prop := ∃ p : Bool × ToricSite, toricSupport p.1 p.2 = Y

def toricInteraction (Y : Finset ToricSite) : LocalObs Y 4 :=
  if h : ToricShape Y then -toricWord Y h.choose.1 h.choose.2 else 0

theorem toricInteraction_term {Y : Finset ToricSite} {b : Bool} {x : ToricSite}
    (he : toricSupport b x = Y) :
    toricInteraction Y = -toricWord Y b x := by
  have h : ToricShape Y := ⟨(b,x),he⟩
  have hp : h.choose = (b,x) := toricSupport_injective (h.choose_spec.trans he.symm)
  rw [toricInteraction,dif_pos h,hp]

theorem toricInteraction_other {Y : Finset ToricSite} (h : ¬ ToricShape Y) :
    toricInteraction Y = 0 := dif_neg h

theorem toricInteraction_empty : toricInteraction ∅ = 0 := by
  apply toricInteraction_other
  rintro ⟨⟨b,x⟩,h⟩
  exact Finset.notMem_empty x (h ▸ toricSupport_center b x)

theorem toricInteraction_hermitian (Y : Finset ToricSite) :
    (toricInteraction Y).IsHermitian := by
  change star (toricInteraction Y) = toricInteraction Y
  unfold toricInteraction
  split
  · rw [star_neg,(toricWord_involution ..).1]
  · exact star_zero _

theorem toricInteraction_range : InteractionRange toricInteraction 1 := by
  intro Y hY y hy z hz
  by_cases h : ToricShape Y
  · exact toricSupport_dist (h.choose_spec.symm ▸ hy) (h.choose_spec.symm ▸ hz)
  · exact (hY (toricInteraction_other h)).elim

theorem ToricShape.shift {Y : Finset ToricSite} (h : ToricShape Y) (v : ToricSite) :
    ToricShape (shiftRegion v Y) := by
  obtain ⟨⟨b,x⟩,rfl⟩ := h
  exact ⟨(b,x+v),(toricSupport_shift v b x).symm⟩

theorem toricInteraction_translate : InteractionTranslates toricInteraction := by
  intro Y v
  obtain ⟨w,rfl⟩ := neg_surjective v
  change toricInteraction (shiftRegion w Y) = _
  by_cases h : ToricShape Y
  · obtain ⟨⟨b,x⟩,he⟩ := h
    have hs : toricSupport b (x+w) = shiftRegion w Y :=
      (toricSupport_shift w b x).symm.trans (congrArg (shiftRegion w) he)
    rw [toricInteraction_term hs,toricInteraction_term he,map_neg,toricWord_shift]
  · have hn : ¬ ToricShape (shiftRegion w Y) := by
      intro hs
      exact h (shiftRegion_inv w Y ▸ hs.shift (-w))
    rw [toricInteraction_other h,toricInteraction_other hn,map_zero]

theorem toricInteraction_commutes : InteractionCommutes toricInteraction := by
  intro D Y W hY hW
  by_cases hy : ToricShape Y
  · by_cases hw : ToricShape W
    · obtain ⟨⟨b,x⟩,he⟩ := hy
      obtain ⟨⟨c,y⟩,hf⟩ := hw
      rw [toricInteraction_term he,toricInteraction_term hf,map_neg,map_neg,
        toricWord_embed hY he.subset,toricWord_embed hW hf.subset]
      exact (toricWord_commute (he.subset.trans hY) (hf.subset.trans hW)).neg_left.neg_right
    · rw [toricInteraction_other hw,map_zero]
      exact Commute.zero_right _
  · rw [toricInteraction_other hy,map_zero]
    exact Commute.zero_left _

end StationaryStates.Common
