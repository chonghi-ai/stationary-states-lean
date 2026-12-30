import StationaryStates.Common.MeanEnvelope

/-! Whole tail and boundary-site contributions to the coarse error.
The shell cutoff m = l − R is uniform in the outer volume. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

variable (d R : ℕ) (c cA : ℝ) (e : ℕ → ℝ) (hd : 1 ≤ d)
    (hc : 0 ≤ c) (hcA : 0 ≤ cA) (he : ∀ j, 0 ≤ e j) (K a : ℝ) (hK : 0 ≤ K) (ha : 0 < a)
    (hex : ∀ j, 1 ≤ j → e j ≤ K*(1+(j:ℝ))^d * Real.exp (-a*j))

include he hK ha hex

theorem meanShell_sum (m N : ℕ) :
    (∑' j, shellTailTerm d N m e j) ≤ 2*d*(meanSide N+2)^d *
      (∑' j, meanEnvelope d K a j) * Real.exp (-(a/2)*m) := by
  let B := 2*(d:ℝ)*(meanSide N+2)^d
  have hp := meanSide_pos N
  have hb : 0 ≤ B := by unfold B; positivity
  let f := fun j => B * meanEnvelope d K a j * Real.exp (-(a/2)*m)
  have hf : Summable f := ((meanEnvelope_summable d K a ha).mul_left B).mul_right _
  have h (j) : shellTailTerm d N m e j ≤ f j := by
    unfold shellTailTerm f
    split
    · rename_i hj
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (meanShell_pow d N j)
        (by positivity)) (he j)).trans ?_
      rw [← mul_assoc, mul_assoc _ _ (e j), mul_assoc B]
      exact mul_le_mul_of_nonneg_left (meanEnvelope_point d e K a hK ha hex m j hj) hb
    · exact mul_nonneg (mul_nonneg hb (meanEnvelope_nonneg d K a hK j)) (Real.exp_pos _).le
  have hs := Summable.of_nonneg_of_le (shellTailTerm_nonneg d N m e he) h hf
  refine (hs.tsum_le_tsum h hf).trans_eq ?_
  unfold f
  rw [tsum_mul_right, tsum_mul_left]

theorem meanBoundary_term (i l : ℕ) :
    3*((balanceBoundary d i l).card:ℝ)*e (l+1) ≤
      3*(meanSide (i+3*l)+2)^d*(∑' j, meanEnvelope d K a j)*Real.exp (-(a/2)*(l-R:ℕ)) := by
  have hh : e (l+1) ≤ (∑' j, meanEnvelope d K a j)*Real.exp (-(a/2)*(l-R:ℕ)) := by
    have ht := meanEnvelope_point d e K a hK ha hex (l-R) (l+1) (by omega)
    have hu := (meanEnvelope_summable d K a ha).le_tsum (l+1)
      (fun j _ => meanEnvelope_nonneg d K a hK j)
    refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le))
    exact le_mul_of_one_le_left (he _) (one_le_pow₀ (by simp; positivity))
  have hp := meanSide_pos (i+3*l)
  rw [mul_assoc (3*_ ^ d)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (meanBoundary_coarse d i l) (by norm_num))
    hh (he _) (by positivity)

include hc in
theorem meanEta_raw (i l : ℕ) :
    let N := i+3*l
    let V := meanSide N + 2
    balanceEta d R c e i l N ≤
      c * V^d * ((4*d+3)*V^d*(∑' j, meanEnvelope d K a j)*Real.exp (-(a/2)*(l-R:ℕ))) := by
  intro N V
  have hu : 0 ≤ 2*(∑' j, shellTailTerm d N (l-R) e j) +
      3*((balanceBoundary d i l).card:ℝ)*e (l+1) :=
    add_nonneg (mul_nonneg (by norm_num) (tsum_nonneg (shellTailTerm_nonneg d N (l-R) e he)))
      (mul_nonneg (by positivity) (he _))
  have hv := meanSide_pos N
  rw [balanceEta, meanSide_card]
  refine mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hv.le (show meanSide N ≤ V by unfold V; linarith) _) hc) ?_ hu
    (by unfold V; positivity)
  unfold V N
  linarith only [meanShell_sum d e he K a hK ha hex (l-R) (i+3*l),
    meanBoundary_term d R e he K a hK ha hex i l]

end StationaryStates.Common
