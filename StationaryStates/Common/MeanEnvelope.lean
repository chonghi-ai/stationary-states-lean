import StationaryStates.Common.MeanVolume
import StationaryStates.Common.ShiftedDecay

/-! Shift the exponential tail in arbitrary dimension. The shell
polynomial and the locality polynomial cost at most two powers of d
in the exponent of the summable envelope. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (d R : ℕ) (c cA : ℝ) (e : ℕ → ℝ) (hd : 1 ≤ d)
    (hc : 0 ≤ c) (hcA : 0 ≤ cA) (he : ∀ j, 0 ≤ e j) (K a : ℝ) (hK : 0 ≤ K) (ha : 0 < a)
    (hex : ∀ j, 1 ≤ j → e j ≤ K*(1+(j:ℝ))^d * Real.exp (-a*j))

def meanEnvelope (j : ℕ) := K * (1+(j:ℝ))^(2*d) * Real.exp (-(a/2)*j)

include hK in
theorem meanEnvelope_nonneg (j : ℕ) : 0 ≤ meanEnvelope d K a j := by
  unfold meanEnvelope
  positivity

include ha in
theorem meanEnvelope_summable : Summable (meanEnvelope d K a) := by
  unfold meanEnvelope
  simp only [mul_assoc]
  exact
    (shifted_exp_summable (2*d) (a/2) (by positivity)).mul_left K

include hK ha hex in
theorem meanEnvelope_point (m j : ℕ) (hj : m < j) :
    (1+(j:ℝ))^d * e j ≤ meanEnvelope d K a j * Real.exp (-(a/2)*m) := by
  calc
    _ ≤ (1+(j:ℝ))^d*(K*(1+(j:ℝ))^d * Real.exp (-a*j)) :=
      mul_le_mul_of_nonneg_left (hex j (by omega)) (by positivity)
    _ = meanEnvelope d K a j * Real.exp (-(a/2)*j) := by
      unfold meanEnvelope
      rw [mul_assoc (K*_ ^ _), ← Real.exp_add,
        show -(a/2)*(j:ℝ) + -(a/2)*j = -a*j by ring, two_mul d, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (show (m:ℝ) ≤ j by exact_mod_cast hj.le)
        (by linarith))) (meanEnvelope_nonneg d K a hK j)

theorem meanShell_pow (N j : ℕ) :
    (2*(N:ℝ) + 2*j + 1)^(d-1) ≤ (meanSide N+2)^d * (1+(j:ℝ))^d := by
  rw [← mul_pow]
  refine (pow_le_pow_right₀ (show 1 ≤ 2*(N:ℝ) + 2*j + 1 by
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) j]) (Nat.sub_le d 1)).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  unfold meanSide
  nlinarith [Nat.cast_nonneg (α := ℝ) j, show 0 ≤ (N:ℝ)*j by positivity]

end StationaryStates.Common
