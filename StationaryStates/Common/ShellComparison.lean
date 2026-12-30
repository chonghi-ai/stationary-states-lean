import StationaryStates.Batch29

/-! Pointwise comparison for the shell with index m+h in A L937 and B L1536. -/
namespace StationaryStates.Common

theorem shifted_shell_le (d N m : ℕ) (K c : ℝ) (hK : 0 < K) (e : ℕ → ℝ)
    (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) (h : ℕ) :
    shellTailTerm d N m e (m+h) ≤
      (2 * (d : ℝ) * K * (2 * ((N : ℝ) + m) + 3)^(d-1) * (1 + (m : ℝ))^d * Real.exp (-c * m)) *
        ((1 + (h : ℝ))^((d-1)+d) * Real.exp (-c * h)) := by
  unfold shellTailTerm
  by_cases hh : 0 < h
  · rw [if_pos (Nat.lt_add_of_pos_right hh)]
    have hr₀ : 2 * ((N : ℝ) + m) + 2 * h + 1 ≤ (2 * ((N : ℝ) + m) + 3) * h := by
      exact_mod_cast shell_radius_le (N+m) h hh
    have hr : 2 * (N : ℝ) + 2 * ↑(m+h) + 1 ≤
        (2 * ((N : ℝ) + m) + 3) * (1 + (h : ℝ)) := by
      rw [Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) m]
    have hp : 1 + ((m+h : ℕ) : ℝ) ≤ (1 + (m : ℝ)) * (1 + (h : ℝ)) := by
      rw [Nat.cast_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) h)]
    have hw : e (m+h) ≤ K * ((1 + (m : ℝ)) * (1 + (h : ℝ)))^d * Real.exp (-c * ↑(m+h)) :=
      (hb (m+h)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp d) hK.le)
        (Real.exp_pos _).le)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hr (d-1)) (by positivity)) hw (he (m+h))
      (by positivity)).trans_eq ?_
    rw [Nat.cast_add, mul_add (-c), Real.exp_add, mul_pow, mul_pow, pow_add]
    ring
  · rw [if_neg (by omega)]
    positivity

end StationaryStates.Common
