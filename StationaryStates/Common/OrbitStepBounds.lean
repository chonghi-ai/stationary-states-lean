import StationaryStates.Batch52

/-! Scalar estimates for the single-site halving argument. Any power above
the volume degree suffices for the iteration count. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

theorem stepCount_ball_cover {d : ℕ} (x : Fin d → ℤ) (Y : Finset (Fin d → ℤ)) :
    ∀ᶠ n : ℕ in atTop, Y ⊆ latticeBall n x := by
  suffices ∀ᶠ n : ℕ in atTop, ∀ y ∈ Y, y ∈ latticeBall n x from
    this.mono fun _ h _ hy => h _ hy
  refine (Y.eventually_all).mpr fun y _ => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (dist y x))] with n h
  exact (mem_latticeBall n x y).mpr h

theorem stepCount_geometric (d k : ℕ) (hk : d < k) (C : ℝ) :
    Tendsto (fun n : ℕ => (1/2 : ℝ)^((2*n+1)^k) *
      Real.exp (C * ((2*n+1 : ℕ) : ℝ)^d)) atTop (𝓝 0) := by
  have hp : 0 < Real.log 2 / 2 := half_pos (Real.log_pos (by norm_num))
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(Real.log 2 / 2) * n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hp)).mpr
      tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hlim
  filter_upwards [((tendsto_const_mul_atTop_of_pos hp).mpr
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)] with n hn
  rw [show (1/2 : ℝ) = Real.exp (-Real.log 2) by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div],
    ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_pow]
  let m := ((2*n+1 : ℕ) : ℝ)
  have hnm : (n : ℝ) ≤ m := by dsimp [m]; push_cast; linarith
  have hm : 1 ≤ m := by dsimp [m]; push_cast; linarith
  have hv : C * m^d ≤ Real.log 2 / 2 * m^k := by
    calc
      _ ≤ (Real.log 2 / 2 * m) * m^d :=
        mul_le_mul_of_nonneg_right (hn.trans (mul_le_mul_of_nonneg_left hnm hp.le))
          (pow_nonneg (zero_le_one.trans hm) _)
      _ = Real.log 2 / 2 * m^(d+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm hk) hp.le
  have hnk : (n : ℝ) ≤ m^k := hnm.trans ((pow_one m).symm.le.trans
    (pow_le_pow_right₀ hm (by omega : 1 ≤ k)))
  change m^k * -Real.log 2 + C * m^d ≤ -(Real.log 2 / 2) * (n : ℝ)
  linarith only [hv, mul_le_mul_of_nonneg_left hnk hp.le]

theorem stepCount_exponential (d k : ℕ) (D c s : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (((2*n+1)^k : ℕ) : ℝ) *
      (s/2 * decayProfile d D c n)) atTop (𝓝 0) := by
  have ht : Summable (fun n : ℕ =>
      ((2*n+1 : ℕ) : ℝ)^k * (1+(n : ℝ))^d * Real.exp (-c * n)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
      ((shifted_exp_summable (k+d) c hc).mul_left ((2 : ℝ)^k))
    intro n
    have hn : ((2*n+1 : ℕ) : ℝ) ≤ 2*(1+(n : ℝ)) := by push_cast; linarith
    calc
      _ ≤ (2*(1+(n : ℝ)))^k * (1+(n : ℝ))^d * Real.exp (-c * n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hn k) (by positivity)) (by positivity)
      _ = _ := by rw [pow_add, mul_pow]; ring
  have h := ht.tendsto_atTop_zero.const_mul (s/2 * D)
  rw [mul_zero] at h
  exact h.congr' (Eventually.of_forall fun n => by dsimp only; rw [decayProfile, Nat.cast_pow]; ring)

end StationaryStates.Common
