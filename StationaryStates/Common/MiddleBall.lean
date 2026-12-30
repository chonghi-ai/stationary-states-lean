import StationaryStates.Batch42

/-! B L687–699. The intermediate region is the same in both volumes.
All distances use the lattice sup metric, including the two odd-radius endpoints. -/
noncomputable section
namespace StationaryStates.Common

variable {d : ℕ} {D D' : Finset (Fin d → ℤ)} {x : Fin d → ℤ}

def middleBall (D : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (i : ℕ) :=
  latticeBall (i / 2) x ∩ D

theorem middleBall_eq (h : D ⊆ D') (i : ℕ) (hi : 1 ≤ i)
    (hz : ∀ z ∈ D' \ D, (i : ℝ) ≤ dist z x) :
    middleBall D x i = middleBall D' x i := by
  apply Finset.Subset.antisymm
  · exact Finset.inter_subset_inter (Finset.Subset.refl _) h
  intro z hm
  obtain ⟨hb, hd⟩ := Finset.mem_inter.mp hm
  refine Finset.mem_inter.mpr ⟨hb, ?_⟩
  by_contra hn
  have hlt : ((i / 2 : ℕ) : ℝ) < i := by exact_mod_cast (show i / 2 < i by omega)
  exact hlt.not_ge ((hz z (Finset.mem_sdiff.mpr ⟨hd, hn⟩)).trans
    ((mem_latticeBall (i / 2) x z).mp hb))

theorem middleBall_geometry (h : D ⊆ D') (hx : x ∈ D) (i : ℕ) (hi : 1 ≤ i)
    (hz : ∀ z ∈ D' \ D, (i : ℝ) ≤ dist z x) :
    let W := middleBall D x i
    W ⊆ D ∧ x ∈ W ∧ (W.card : ℝ) ≤ (1 + (i : ℝ))^d ∧
      (∀ z ∈ D' \ W, ((i / 2 : ℕ) : ℝ) ≤ dist z x) ∧
      (∀ z ∈ D' \ D, ∀ y ∈ W, ((i / 2 : ℕ) : ℝ) ≤ dist z y) := by
  intro W
  refine ⟨Finset.inter_subset_right, Finset.mem_inter.mpr ⟨center_in_ball _ _, hx⟩, ?_, ?_, ?_⟩
  · have hball : W ⊆ latticeBall (i / 2) x := Finset.inter_subset_left
    have hcard := Finset.card_le_card hball
    rw [card_latticeBall] at hcard
    have hle : W.card ≤ (1 + i)^d :=
      hcard.trans (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast hle
  · change ∀ z ∈ D' \ middleBall D x i, _
    rw [middleBall_eq h i hi hz]
    intro z hm
    obtain ⟨hd, hn⟩ := Finset.mem_sdiff.mp hm
    exact le_of_not_gt fun hb =>
      hn (Finset.mem_inter.mpr ⟨(mem_latticeBall (i / 2) x z).mpr hb.le, hd⟩)
  · intro z hm y hy
    have hdist := (mem_latticeBall (i / 2) x y).mp (Finset.mem_inter.mp hy).1
    have htwo : 2 * ((i / 2 : ℕ) : ℝ) ≤ i :=
      by exact_mod_cast (show 2 * (i / 2) ≤ i by omega)
    linarith [hz z hm, dist_triangle z y x]

end StationaryStates.Common
