import StationaryStates.Common.TailTerms

/-! Finite subsets of the whole lattice and their contributions outside a fixed box. -/
namespace StationaryStates.Common

theorem finite_latticeBox_cover {d : ℕ} (N m : ℕ) (s : Finset (Fin d → ℤ)) :
    ∃ H : ℕ, m ≤ H ∧ s ⊆ latticeBox d (N+H) := by
  let radius (y : Fin d → ℤ) := Finset.univ.sup fun i => (y i).natAbs
  refine ⟨max m (s.sup radius), le_max_left _ _, ?_⟩
  intro y hy
  apply (mem_latticeBall_iff_coord _ 0 y).mpr
  intro i
  have hi : (y i).natAbs ≤ radius y :=
    Finset.le_sup (f := fun k => (y k).natAbs) (Finset.mem_univ i)
  have hs := Finset.le_sup (f := radius) hy
  simp only [Pi.zero_apply]
  omega

theorem outerError_sum_le {d : ℕ} (N m H : ℕ) (f : (Fin d → ℤ) → ℝ)
    (hf : ∀ y, 0 ≤ f y) (s : Finset (Fin d → ℤ)) (hsub : s ⊆ latticeBox d (N+H)) :
    ∑ y ∈ s, outerError d N m f y ≤ ∑ y ∈ latticeBox d (N+H) \ latticeBox d (N+m), f y := by
  calc
    _ = ∑ y ∈ s \ latticeBox d (N+m), outerError d N m f y := by
      symm
      refine Finset.sum_subset Finset.sdiff_subset ?_
      intro y hy hout
      have hin : y ∈ latticeBox d (N+m) := by
        by_contra h
        exact hout (Finset.mem_sdiff.mpr ⟨hy,h⟩)
      exact if_pos hin
    _ = ∑ y ∈ s \ latticeBox d (N+m), f y :=
      Finset.sum_congr rfl fun _ hy => if_neg (Finset.mem_sdiff.mp hy).2
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hf y)
      intro y hy
      obtain ⟨hs, ho⟩ := Finset.mem_sdiff.mp hy
      exact Finset.mem_sdiff.mpr ⟨hsub hs, ho⟩

end StationaryStates.Common
