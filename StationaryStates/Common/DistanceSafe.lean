import StationaryStates.Batch23

/-! Strict pointwise separation pays for at most one diameter per overlap. -/
namespace StationaryStates.Common

/-- A chain of k tests uses at most k-1 diameters before the last test. -/
theorem safe_of_diameter {Ω ι : Type} [PseudoMetricSpace Ω] [DecidableEq Ω]
    (I : Finset ι) (D : ι → Finset Ω) (r : ℝ) (hr : 0 ≤ r)
    (hdiam : ∀ i ∈ I, ∀ x ∈ D i, ∀ y ∈ D i, dist x y ≤ r)
    (R X : Finset Ω) (k : ℕ) (hk : 1 ≤ k)
    (hsep : ∀ x ∈ X, ∀ y ∈ R, r * ((k-1 : ℕ) : ℝ) < dist x y) :
    Safe I D R k X := by
  induction k generalizing X with
  | zero => exact (Nat.not_succ_le_zero 0 hk).elim
  | succ j ih =>
    rw [safe_succ_iff]
    simp only [Nat.succ_sub_one] at hsep
    constructor
    · refine Finset.disjoint_left.mpr fun x hx hy => ?_
      have hxx := hsep x hx x hy
      rw [dist_self] at hxx
      exact (mul_nonneg hr (Nat.cast_nonneg j)).not_gt hxx
    · intro i hi
      obtain ⟨hiI, hover⟩ := (mem_nearIndices I D X i).mp hi
      obtain ⟨x, hx, hxi⟩ := Finset.not_disjoint_iff.mp hover
      by_cases hj : 1 ≤ j
      · refine ih (D i) hj ?_
        intro z hz y hy
        have h := (hsep x hx y hy).trans_le (dist_triangle x z y)
        rw [Nat.cast_sub hj, Nat.cast_one, mul_sub, mul_one, sub_lt_iff_lt_add']
        exact h.trans_le (add_le_add_left (hdiam i hiI x hxi z hz) _)
      · have hj0 : j = 0 := Nat.eq_zero_of_not_pos hj
        rw [hj0]
        exact safe_zero I D R (D i)

end StationaryStates.Common
