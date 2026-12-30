import StationaryStates.Batch29

/-! Reindex the strict shell tail at m. The shifted zeroth term still vanishes. -/
namespace StationaryStates.Common

theorem shell_shift_eval (d N m : ℕ) (e : ℕ → ℝ) (h : ℕ) :
    shellTailTerm d N m e (m+h) =
      if 0 < h then 2 * (d : ℝ) * (2 * ((N : ℝ) + m) + 2 * h + 1)^(d-1) * e (m+h)
      else 0 := by
  unfold shellTailTerm
  simp only [show m < m + h ↔ 0 < h by omega, Nat.cast_add,
    show 2 * (N : ℝ) + 2 * ((m : ℝ) + h) = 2 * ((N : ℝ) + m) + 2 * h by ring]

theorem shell_tail_reindex (d N m : ℕ) (e : ℕ → ℝ)
    (hs : Summable (fun h : ℕ => shellTailTerm d N m e (m+h))) :
    Summable (shellTailTerm d N m e) ∧
    (∑' j, shellTailTerm d N m e j) = ∑' h : ℕ, shellTailTerm d N m e (m+h) := by
  have hfull : Summable (shellTailTerm d N m e) := by
    apply (summable_nat_add_iff m).mp
    simpa only [Nat.add_comm m] using hs
  have hinit : ∑ j ∈ Finset.range m, shellTailTerm d N m e j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact if_neg (not_lt.mpr (Finset.mem_range.mp hj).le)
  refine ⟨hfull, ?_⟩
  rw [← hfull.sum_add_tsum_nat_add m, hinit, zero_add]
  exact tsum_congr fun h => by rw [Nat.add_comm h m]

end StationaryStates.Common
