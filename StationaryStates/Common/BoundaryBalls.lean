import StationaryStates.Batch24

/-! Interior generators keep their full balls. The two test supports use
an enlarged ambient box in A and an intersection in B. -/
namespace StationaryStates.Common

variable {d : ℕ}

theorem origin_ball_mono {a b : ℕ} (hab : a ≤ b) :
    latticeBall a (0 : Fin d → ℤ) ⊆ latticeBall b 0 := by
  intro z hz
  exact (mem_latticeBall b 0 z).mpr
    (((mem_latticeBall a 0 z).mp hz).trans (Nat.cast_le.mpr hab))

theorem interior_ball_subset (N m : ℕ) (hm : m ≤ N) {x : Fin d → ℤ}
    (hx : x ∈ latticeBall (N-m) 0) : latticeBall m x ⊆ latticeBall N 0 := by
  intro z hz
  apply (mem_latticeBall N 0 z).mpr
  refine (dist_triangle z x 0).trans ?_
  have h := add_le_add ((mem_latticeBall m x z).mp hz) ((mem_latticeBall (N-m) 0 x).mp hx)
  rw [← Nat.cast_add, Nat.add_sub_of_le hm] at h
  exact h

theorem boundary_full_subset (n m : ℕ) {y : Fin d → ℤ}
    (hy : y ∈ latticeBall (n+m) 0) : latticeBall m y ⊆ latticeBall (n+2*m) 0 := by
  apply interior_ball_subset (n+2*m) m (by omega)
  rw [show n + 2*m - m = n+m by omega]
  exact hy

theorem boundary_cut_far (N m : ℕ) (y : Fin d → ℤ) :
    ∀ z ∈ latticeBall N 0 \ (latticeBall m y ∩ latticeBall N 0), (m : ℝ) < dist z y := by
  intro z hz
  obtain ⟨hzN, hnot⟩ := Finset.mem_sdiff.mp hz
  exact lt_of_not_ge fun h => hnot (Finset.mem_inter.mpr ⟨(mem_latticeBall m y z).mpr h, hzN⟩)

end StationaryStates.Common
