import StationaryStates.Common.BalanceSizes

/-! Comparison of reciprocal boundary weights with the harmonic series.
The comparison constant may depend on the initial scale. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

theorem balance_harmonic_diverges :
    ¬ Summable (fun k : ℕ => ((k : ℝ)+1)⁻¹) := by
  intro hs
  let f := fun k : ℕ => ((k : ℝ)+1)⁻¹
  have hh : ∀ n : ℕ, 1/2 ≤ ∑' k : ℕ, f (k+n) := by
    intro n
    have h := (summable_nat_add_iff n).mpr hs
    refine le_trans ?_ (h.sum_le_tsum (Finset.range (n+1)) (fun _ _ => by positivity))
    calc
      (1:ℝ)/2 = ∑ _k ∈ Finset.range (n+1), (2*((n:ℝ)+1))⁻¹ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : (k:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        unfold f
        rw [Nat.cast_add]
        exact inv_anti₀ (by positivity) (by linarith)
  have h := ge_of_tendsto (tendsto_sum_nat_add f) (Eventually.of_forall hh)
  norm_num at h

theorem balance_reciprocal_diverges (m : ℕ → ℝ) (hm : ∀ k, 0 < m k)
    (C : ℝ) (h : ∀ k : ℕ, m k ≤ C*((k : ℝ)+1)) :
    ¬ Summable (fun k => (m k)⁻¹) := by
  intro hs
  apply balance_harmonic_diverges
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hs.mul_left C)
  intro k
  rw [inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (hm k), one_mul]
  exact h k

theorem balanceIndex_lower (L : ℕ → ℕ) (hl : ∀ i, 1 ≤ L i) (i k : ℕ) :
    i+2*k ≤ balanceIndex L i k := by
  induction k with
  | zero => simp [balanceIndex_zero]
  | succ k ih =>
    rw [balanceIndex_succ]
    have := hl (balanceIndex L i k)
    omega

theorem balanceIndex_constant (l i k : ℕ) :
    balanceIndex (fun _ => l) i k = i + 2*l*k := by
  induction k with
  | zero => simp [balanceIndex_zero]
  | succ k ih => rw [balanceIndex_succ, ih]; ring

theorem balanceBoundary_constant (d i l k : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 2) :
    (balanceBoundary d (balanceIndex (fun _ => l) i k) l).card ≤
      4*l*d*(2*i+4*l+1)*(k+1) := by
  rw [balanceIndex_constant]
  refine (balanceBoundary_le _ _ _ hd).trans ?_
  rw [mul_assoc (4*l*d)]
  apply Nat.mul_le_mul_left
  have hp := Nat.pow_le_pow_right (n := 2*(i+2*l*k)+4*l+1)
    (by omega) (show d-1 ≤ 1 by omega)
  refine hp.trans ?_
  rw [pow_one]
  nlinarith

end StationaryStates.Common
