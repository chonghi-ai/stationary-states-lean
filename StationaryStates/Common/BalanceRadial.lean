import StationaryStates.Common.BalanceSizes

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d i : ℕ}

theorem balance_inside_sum (f : (Fin d → ℤ) → ℝ) (g : ℕ → ℝ)
    (h : ∀ k ≤ i, ∀ x ∈ latticeBox d k, f x ≤ g k) :
    ∑ x ∈ latticeBox d i, f x ≤
      g 0 + ∑ k ∈ Finset.range i, ((boxShell d 0 (k+1)).card : ℝ) * g (k+1) := by
  induction i with
  | zero =>
    refine (Finset.sum_le_sum (fun x hx => h 0 le_rfl x hx)).trans_eq ?_
    simp [latticeBox,card_latticeBall]
  | succ i ih =>
    have hp := ih (fun k hk => h k (by omega))
    have hu : latticeBox d i ⊆ latticeBox d (i+1) := origin_ball_mono (by omega)
    have he : latticeBox d (i+1) \ latticeBox d i = boxShell d 0 (i+1) := by
      rw [boxShell_succ,zero_add]
    rw [← Finset.sum_sdiff hu,he,Finset.sum_range_succ,← add_assoc,add_comm (∑ _ ∈ boxShell _ _ _, _)]
    refine add_le_add hp ((Finset.sum_le_sum (fun x hx => h _ le_rfl x ?_)).trans_eq ?_)
    · rw [← he] at hx
      exact (Finset.mem_sdiff.mp hx).1
    · rw [Finset.sum_const,nsmul_eq_mul]

theorem balance_radial_sum (hd : 1 ≤ d) (f : (Fin d → ℤ) → ℝ) (g : ℕ → ℝ)
    (hg : ∀ k ≤ i, 0 ≤ g k) (h : ∀ k ≤ i, ∀ x ∈ latticeBox d k, f x ≤ g k) :
    ∑ x ∈ latticeBox d i, f x ≤
      ∑ k ∈ Finset.range (i+1), 2 * (d:ℝ) * (2*(k:ℝ)+1)^(d-1) * g k := by
  refine (balance_inside_sum f g h).trans ?_
  rw [Finset.sum_range_succ']
  conv_rhs => rw [add_comm]
  refine add_le_add ?_ (Finset.sum_le_sum (fun k hk => ?_))
  · have h0 := hg 0 (Nat.zero_le i)
    have hh : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    simp only [Nat.cast_zero,mul_zero,zero_add,one_pow,mul_one]
    exact le_mul_of_one_le_left h0 (by linarith)
  · refine mul_le_mul_of_nonneg_right ?_ (hg _ (Finset.mem_range.mp hk))
    have hcard := card_boxShell_le d 0 (k+1) hd (by omega)
    rw [mul_zero,zero_add] at hcard
    exact_mod_cast hcard

end StationaryStates.Common
