import StationaryStates.Common.BoxShell

/-! Exact integer distance from a point to the original finite cube. -/
namespace StationaryStates.Common

/-- Clipping every coordinate to [-N,N] gives a witness in the original box. -/
theorem mem_latticeBox_add_iff {d : ℕ} (N j : ℕ) (y : Fin d → ℤ) :
    y ∈ latticeBox d (N+j) ↔ ∃ x ∈ latticeBox d N, dist y x ≤ (j : ℝ) := by
  constructor
  · intro hy
    let x : Fin d → ℤ := fun i => max (-(N : ℤ)) (min (y i) (N : ℤ))
    refine ⟨x, (mem_latticeBall_iff_coord N 0 x).mpr ?_,
      (mem_latticeBall j x y).mp ((mem_latticeBall_iff_coord j x y).mpr ?_)⟩
    · intro i
      simp only [x, Pi.zero_apply]
      omega
    · intro i
      have h := (mem_latticeBall_iff_coord (N+j) 0 y).mp hy i
      simp only [Pi.zero_apply] at h
      unfold x
      omega
  · rintro ⟨x, hx, hy⟩
    apply (mem_latticeBall (N+j) 0 y).mpr
    rw [Nat.cast_add, add_comm]
    exact (dist_triangle y x 0).trans (add_le_add hy ((mem_latticeBall N 0 x).mp hx))

/-- A shell index is the minimum distance, attained in the original box. -/
theorem mem_boxShell_iff_distance {d : ℕ} (N j : ℕ) (hj : 1 ≤ j) (y : Fin d → ℤ) :
    y ∈ boxShell d N j ↔
      (∀ x ∈ latticeBox d N, (j : ℝ) ≤ dist y x) ∧ ∃ x ∈ latticeBox d N, dist y x = (j : ℝ) := by
  rw [boxShell, Finset.mem_sdiff, show N+j-1 = N+(j-1) by omega,
    mem_latticeBox_add_iff, mem_latticeBox_add_iff]
  constructor
  · rintro ⟨⟨x, hx, hdist⟩, hout⟩
    have hlow : ∀ z ∈ latticeBox d N, (j : ℝ) ≤ dist y z := by
      intro z hz
      apply le_of_not_gt
      intro h
      refine hout ⟨z, hz, (mem_latticeBall (j-1) z y).mp
        ((mem_latticeBall_iff_coord (j-1) z y).mpr ?_)⟩
      intro i
      have hi := (dist_le_pi_dist y z i).trans_lt h
      rw [Int.dist_eq', ← Int.cast_natCast (R := ℝ) j, Int.cast_lt, abs_lt] at hi
      omega
    exact ⟨hlow, x, hx, le_antisymm hdist (hlow x hx)⟩
  · rintro ⟨hlow, x, hx, hdist⟩
    refine ⟨⟨x, hx, hdist.le⟩, ?_⟩
    rintro ⟨z, hz, hdist'⟩
    exact (not_lt_of_ge ((hlow z hz).trans hdist')) (Nat.cast_lt.mpr (by omega))

end StationaryStates.Common
