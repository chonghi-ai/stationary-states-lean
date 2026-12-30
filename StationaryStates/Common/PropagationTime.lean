import StationaryStates.Batch22

/-! Exact time factor for one more Duhamel integral. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory

def propagationWeight (m s : ℝ) (k : ℕ) : ℝ :=
  (m * s) ^ k / (k.factorial : ℝ)

theorem propagationWeight_one (m s : ℝ) : propagationWeight m s 1 = m * s := by
  simp [propagationWeight]

theorem propagationWeight_nonneg {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (k : ℕ) :
    0 ≤ propagationWeight m s k :=
  div_nonneg (pow_nonneg (mul_nonneg hm hs) k) (Nat.cast_nonneg _)

theorem propagationWeight_integrable (m s : ℝ) (k : ℕ) :
    IntervalIntegrable (fun u => propagationWeight m u k) volume 0 s := by
  have hc : Continuous (fun u : ℝ => propagationWeight m u k) := by
    unfold propagationWeight
    exact ((continuous_const.mul continuous_id).pow k).div_const _
  exact hc.intervalIntegrable _ _

theorem propagationWeight_integral (m s : ℝ) (k : ℕ) :
    m * (∫ u in (0 : ℝ)..s, propagationWeight m u k) = propagationWeight m s (k+1) := by
  simp only [propagationWeight, mul_pow]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ m k, div_mul_eq_div_div]
  ring

end StationaryStates.Common
