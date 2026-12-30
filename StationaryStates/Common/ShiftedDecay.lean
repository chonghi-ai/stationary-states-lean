import StationaryStates.Batch28

/-! Polynomial times exponential decay, with the original exponent after the shift. -/
namespace StationaryStates.Common

theorem shifted_exp_summable (d : ℕ) (c : ℝ) (hc : 0 < c) :
    Summable (fun j : ℕ => (1 + (j : ℝ))^d * Real.exp (-c * j)) := by
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul d hc).comp_injective Nat.succ_injective
  refine (hs.mul_right (Real.exp c)).congr ?_
  intro j
  simp only [Function.comp_apply, Nat.cast_succ, mul_assoc, ← Real.exp_add]
  rw [show -c * ((j : ℝ) + 1) + c = -c * j by ring, add_comm (j : ℝ) 1]

theorem shifted_exp_uniform (d : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, (1 + (j : ℝ))^d * Real.exp (-c * j) ≤ B := by
  let g : ℕ → ℝ := fun j => (1 + (j : ℝ))^d * Real.exp (-c * j)
  have hs : Summable g := shifted_exp_summable d c hc
  have hp (j : ℕ) : 0 < g j := by unfold g; positivity
  have hbound (j : ℕ) : g j ≤ ∑' i, g i := hs.le_tsum j (fun i _ => (hp i).le)
  exact ⟨∑' i, g i, (hp 0).trans_le (hbound 0), hbound⟩

end StationaryStates.Common
