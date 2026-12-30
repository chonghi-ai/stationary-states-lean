import StationaryStates.Common.BoxShell

/-! Disjoint shells exhaust a finite annulus, including its outer layer. -/
namespace StationaryStates.Common

theorem boxShell_disjoint (d N : ℕ) {i j : ℕ} (hne : i ≠ j) :
    Disjoint (boxShell d N i) (boxShell d N j) := by
  have aux (a b : ℕ) (h : a < b) : Disjoint (boxShell d N a) (boxShell d N b) := by
    have hin : latticeBox d (N+a) ⊆ latticeBox d (N+b-1) :=
      origin_ball_mono (by omega)
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      (Finset.mem_sdiff.mp hb).2 (hin (Finset.mem_sdiff.mp ha).1)
  rcases lt_or_gt_of_ne hne with h | h
  · exact aux i j h
  · exact (aux j i h).symm

theorem boxShell_partition (d N m H : ℕ) (hmH : m ≤ H) :
    latticeBox d (N+H) \ latticeBox d (N+m) =
      (Finset.Ioc m H).biUnion (boxShell d N) ∧
    (↑(Finset.Ioc m H) : Set ℕ).PairwiseDisjoint (boxShell d N) := by
  refine ⟨?_, fun _ _ _ _ h => boxShell_disjoint d N h⟩
  induction H, hmH using Nat.le_induction with
  | base => rw [Finset.Ioc_self, Finset.biUnion_empty, Finset.sdiff_self]
  | succ H h ih =>
    have hstep : Finset.Ioc m (H+1) = insert (H+1) (Finset.Ioc m H) := by
      ext j
      rw [Finset.mem_insert, Finset.mem_Ioc, Finset.mem_Ioc]
      omega
    rw [hstep, Finset.biUnion_insert, ← ih, boxShell_succ, ← Nat.add_assoc]
    exact (Finset.sdiff_union_sdiff_cancel
      (origin_ball_mono (Nat.le_succ (N+H))) (origin_ball_mono (Nat.add_le_add_left h N))).symm

theorem sum_boxShell (d N m H : ℕ) (hmH : m ≤ H) (f : (Fin d → ℤ) → ℝ) :
    ∑ y ∈ latticeBox d (N+H) \ latticeBox d (N+m), f y =
      ∑ j ∈ Finset.Ioc m H, ∑ y ∈ boxShell d N j, f y := by
  obtain ⟨hp, hd⟩ := boxShell_partition d N m H hmH
  rw [hp, Finset.sum_biUnion hd]

end StationaryStates.Common
