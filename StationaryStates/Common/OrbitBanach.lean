import StationaryStates.Common.ShiftRegion

/-! Uniform smallness of the fraction of sites in every translated
lattice ball, and closure under finite unions. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Classical

variable {d : ℕ} {E F : Set (Fin d → ℤ)}

def siteCount (E : Set (Fin d → ℤ)) (n : ℕ) (z : Fin d → ℤ) : ℝ :=
  ((latticeBall n z).filter (· ∈ E)).card

def UpperBanachZero (E : Set (Fin d → ℤ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ z, siteCount E n z < ε * (latticeBox d n).card

theorem siteCount_translate (E : Set (Fin d → ℤ)) (n : ℕ) (z v : Fin d → ℤ) :
    siteCount {x | x + v ∈ E} n z = siteCount E n (z+v) := by
  unfold siteCount
  apply congrArg Nat.cast
  apply Finset.card_bij (fun x _ => x+v)
  · intro x hx
    rw [Finset.mem_filter,mem_latticeBall] at hx ⊢
    rw [dist_add_right]
    exact hx
  · exact fun _ _ _ _ h => add_right_cancel h
  · intro x hx
    refine ⟨x-v,?_,sub_add_cancel _ _⟩
    rw [Finset.mem_filter,mem_latticeBall] at hx ⊢
    rw [Set.mem_setOf_eq,sub_add_cancel,← dist_add_right _ _ v,sub_add_cancel]
    exact hx

theorem siteCount_box (E : Set (Fin d → ℤ)) (n : ℕ) (z : Fin d → ℤ) :
    siteCount E n z = ((latticeBox d n).filter (fun x => x + z ∈ E)).card := by
  have h := siteCount_translate E n 0 z
  rw [zero_add] at h
  exact h.symm

theorem UpperBanachZero.translate (h : UpperBanachZero E) (v : Fin d → ℤ) :
    UpperBanachZero {x | x + v ∈ E} := by
  intro ε hε
  filter_upwards [h ε hε] with n hn z
  rw [siteCount_translate]
  exact hn (z+v)

theorem UpperBanachZero.mono (h : UpperBanachZero F) (hs : E ⊆ F) : UpperBanachZero E := by
  intro ε hε
  filter_upwards [h ε hε] with n hn z
  exact lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card
    (Finset.monotone_filter_right _ (fun _ _ hx => hs hx)))) (hn z)

theorem UpperBanachZero.union (he : UpperBanachZero E) (hf : UpperBanachZero F) :
    UpperBanachZero (E ∪ F) := by
  intro ε hε
  filter_upwards [he _ (half_pos hε),hf _ (half_pos hε)] with n hn hm z
  have h : siteCount (E ∪ F) n z ≤ siteCount E n z + siteCount F n z := by
    unfold siteCount
    simp only [Set.mem_union,Finset.filter_or]
    exact_mod_cast Finset.card_union_le _ _
  exact h.trans_lt ((add_lt_add (hn z) (hm z)).trans_eq (by rw [← add_mul,add_halves]))

theorem upperBanachZero_biUnion {ι : Type} (I : Finset ι) (E : ι → Set (Fin d → ℤ))
    (h : ∀ i ∈ I, UpperBanachZero (E i)) : UpperBanachZero (⋃ i ∈ I, E i) := by
  induction I using Finset.induction_on with
  | empty =>
    intro ε hε
    filter_upwards with n z
    simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,siteCount,
      Set.notMem_empty,Finset.filter_false,Finset.card_empty,Nat.cast_zero,latticeBox,
      card_latticeBall]
    positivity
  | @insert a I ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self _ _)).union (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end StationaryStates.Common
