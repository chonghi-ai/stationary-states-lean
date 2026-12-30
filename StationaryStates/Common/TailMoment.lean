import StationaryStates.Common.TailTerms

/-! Fixed-radius comparison with the positive-index moment in B L705–706. -/
namespace StationaryStates.Common

theorem shell_radius_le (N j : ℕ) (hj : 1 ≤ j) :
    2*N+2*j+1 ≤ (2*N+3)*j := by
  have hn := Nat.mul_le_mul_left (2*N) hj
  rw [Nat.add_mul]
  omega

theorem shellTailTerm_summable (d N m : ℕ) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hs : Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0)) :
    Summable (shellTailTerm d N m e) := by
  let C := 2 * (d : ℝ) * (2 * (N : ℝ) + 3)^(d-1)
  refine Summable.of_nonneg_of_le (shellTailTerm_nonneg d N m e he) ?_ (hs.mul_left C)
  intro j
  unfold shellTailTerm
  by_cases h : m < j
  · have hj : 0 < j := lt_of_le_of_lt (Nat.zero_le m) h
    rw [if_pos h, if_pos hj]
    have hr : 2 * (N : ℝ) + 2 * j + 1 ≤ (2 * (N : ℝ) + 3) * j := by
      exact_mod_cast shell_radius_le N j hj
    calc
      _ ≤ 2 * (d : ℝ) * ((2 * (N : ℝ) + 3) * j)^(d-1) * e j :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)) (he j)
      _ = _ := by rw [mul_pow]; unfold C; ring
  · rw [if_neg h]
    apply mul_nonneg (by unfold C; positivity)
    split
    · exact mul_nonneg (by positivity) (he j)
    · exact le_rfl

end StationaryStates.Common
