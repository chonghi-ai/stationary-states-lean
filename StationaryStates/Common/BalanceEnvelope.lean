import StationaryStates.Common.BalanceLineWeights

/-! Split off three quarters of the exponential for the scale cutoff.
The remaining quadratic-exponential envelope is summable and bounds
both the shell tail and the single boundary term. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (R : ℕ) (c : ℝ) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) (C a : ℝ)
    (hC : 0 < C) (ha : 0 < a)
    (hex : ∀ j, 1 ≤ j → e j ≤ C*(1+(j:ℝ))*Real.exp (-a*j))

def balanceEnvelope (C a : ℝ) (j : ℕ) :=
  C*(1+(j:ℝ))^2 * Real.exp (-(a/4)*j)

include hC in
theorem balanceEnvelope_nonneg (j : ℕ) : 0 ≤ balanceEnvelope C a j := by
  unfold balanceEnvelope
  positivity

include ha in
theorem balanceEnvelope_summable : Summable (balanceEnvelope C a) := by
  have h : 0 < a/4 := by positivity
  have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 h
  have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 h
  have h2 := Real.summable_pow_mul_exp_neg_nat_mul 2 h
  refine (((h0.add (h1.mul_left 2)).add h2).mul_left C).congr ?_
  intro j
  unfold balanceEnvelope
  ring

include hC ha hex in
theorem balanceEnvelope_point (m j : ℕ) (hj : m < j) :
    (1+(j:ℝ))*e j ≤ balanceEnvelope C a j * Real.exp (-(3*a/4)*m) := by
  calc
    _ ≤ (1+(j:ℝ))*(C*(1+(j:ℝ))*Real.exp (-a*j)) :=
      mul_le_mul_of_nonneg_left (hex j (by omega)) (by positivity)
    _ = balanceEnvelope C a j * Real.exp (-(3*a/4)*j) := by
      unfold balanceEnvelope
      rw [mul_assoc (C*_ ^ 2), ← Real.exp_add,
        show -(a/4)*(j:ℝ) + -(3*a/4)*j = -a*j by ring]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (balanceEnvelope_nonneg C a hC j)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (show (m:ℝ) ≤ j by exact_mod_cast hj.le) (by linarith))

include he hC ha hex in
theorem balanceEnvelope_shell (m N : ℕ) :
    (∑' j, shellTailTerm 1 N m e j) ≤
      2*(∑' j, balanceEnvelope C a j)*Real.exp (-(3*a/4)*m) := by
  let f := fun j => 2*balanceEnvelope C a j*Real.exp (-(3*a/4)*m)
  have hf : Summable f := ((balanceEnvelope_summable C a ha).mul_left 2).mul_right _
  have h (j) : shellTailTerm 1 N m e j ≤ f j := by
    unfold shellTailTerm f
    split
    · rename_i hj
      simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
      linarith only [balanceEnvelope_point e C a hC ha hex m j hj,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (he j)]
    · exact mul_nonneg (mul_nonneg (by norm_num) (balanceEnvelope_nonneg C a hC j))
        (Real.exp_pos _).le
  have hs := Summable.of_nonneg_of_le (shellTailTerm_nonneg 1 N m e he) h hf
  refine (hs.tsum_le_tsum h hf).trans_eq ?_
  unfold f
  rw [tsum_mul_right, tsum_mul_left]

end StationaryStates.Common
