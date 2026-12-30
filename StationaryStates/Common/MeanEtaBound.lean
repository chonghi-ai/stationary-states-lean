import StationaryStates.Common.MeanTail

/-! The locality error divided by the original volume has a uniform
inverse-side bound, with no dependence on the box index. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (d R : ℕ) (c cA : ℝ) (e : ℕ → ℝ) (hd : 1 ≤ d)
    (hc : 0 ≤ c) (hcA : 0 ≤ cA) (he : ∀ j, 0 ≤ e j) (K a : ℝ) (hK : 0 ≤ K) (ha : 0 < a)
    (hex : ∀ j, 1 ≤ j → e j ≤ K*(1+(j:ℝ))^d * Real.exp (-a*j))

def meanEtaCost := c * (4*(d:ℝ)+3) * (∑' j, meanEnvelope d K a j) *
  Real.exp (a/2*R) * (meanVolumeCost d R a ^ d)^2

include hc he hK ha hex in
theorem meanEta_bound (i : ℕ) :
    let l := meanRadius d R a i
    balanceEta d R c e i l (i+3*l) / (latticeBox d i).card ≤
      meanEtaCost d R c K a / meanSide i := by
  intro l
  let V := meanSide (i+3*l) + 2
  let M := meanVolumeCost d R a
  let x := meanSide i
  let F := ∑' j, meanEnvelope d K a j
  let A := c * (4*(d:ℝ)+3) * F * Real.exp (a/2*R)
  have hf : 0 ≤ F := tsum_nonneg (meanEnvelope_nonneg d K a hK)
  have hp : 0 ≤ A := by unfold A; positivity
  have hx : 0 < x := meanSide_pos i
  have hv : 0 < V := add_pos (meanSide_pos _) (by norm_num)
  have hs : V^d ≤ (M*x)^d := pow_le_pow_left₀ hv.le (meanVolume_linear d R a ha i) _
  have hl : R ≤ l := (Nat.le_succ R).trans (meanRadius_lower d R a i)
  have hc' : 0 ≤ meanEtaCost d R c K a := mul_nonneg hp (sq_nonneg _)
  have hu : balanceEta d R c e i l (i+3*l) ≤
      meanEtaCost d R c K a * (x^d)^2 * Real.exp (-(a/2)*l) := by
    refine (meanEta_raw d R c e hc he K a hK ha hex i l).trans ?_
    calc
      _ = A * (V^d)^2 * Real.exp (-(a/2)*l) := by
        rw [Nat.cast_sub hl, show -(a/2)*((l:ℝ)-R) = a/2*R + -(a/2)*l by ring, Real.exp_add]
        unfold A V F
        ring
      _ ≤ A * ((M*x)^d)^2 * Real.exp (-(a/2)*l) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hs 2) hp) (Real.exp_pos _).le
      _ = _ := by
        rw [mul_pow, mul_pow, ← mul_assoc A]
        rfl
  rw [meanSide_card]
  refine (div_le_div_of_nonneg_right hu (pow_nonneg hx.le d)).trans ?_
  apply (div_le_div_iff₀ (pow_pos hx d) hx).mpr
  have hb := mul_le_mul_of_nonneg_left (meanRadius_exp d R a ha i)
    (mul_nonneg hc' (pow_nonneg hx.le d))
  rw [mul_one] at hb
  refine le_trans (le_of_eq ?_) hb
  unfold x l
  rw [pow_succ]
  ring

end StationaryStates.Common
