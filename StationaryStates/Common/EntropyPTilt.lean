import StationaryStates.Common.EntropyPositive

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
theorem cos_half_strip (hs : |s| < 1/2) :
    1/2 - |s| ≤ cos (π*s) := by
  let x := 1-2 * |s|
  have hx : 0 ≤ x := by unfold x;linarith
  have hx1 : x ≤ 1 := by unfold x;linarith [abs_nonneg s]
  have h := neg_le_of_abs_le (sin_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx]))
  rw [abs_of_nonneg hx] at h
  have hp : x^3 ≤ x := pow_le_of_le_one hx hx1 (by decide)
  have hq : x^4 ≤ x := pow_le_of_le_one hx hx1 (by decide)
  have ht : x/2 ≤ sin x := by linarith
  rw [show 1/2-|s| = x/2 by unfold x;ring,← cos_abs,abs_mul,abs_of_pos pi_pos,
    ← sin_pi_div_two_sub]
  refine ht.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith [mul_nonneg pi_pos.le (abs_nonneg s)]) ?_)
  nlinarith [two_le_pi,show π/2 - π * |s| = π/2*x by unfold x;ring]

theorem entropyP_lower (hβ : 0 < β) (hs : |s| < 1/2) (t : ℝ) :
    (1/2-|s|) / β * exp (-(2*π/β) * |t|) ≤ entropyP β s t := by
  let x := 2*π*t/β
  have hx : |x| = 2*π/β * |t| := by
    unfold x
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*π),abs_of_pos hβ]
    ring
  have hc := sechStrip_cos (entropyAngle hs)
  have hp := cosh_pos x
  have he : cosh x ≤ exp |x| := by
    rw [← cosh_abs,cosh_eq]
    linarith [exp_le_exp.mpr (show -|x| ≤ |x| by linarith [abs_nonneg x])]
  have hd : sinh x ^ 2 + cos (π*s)^2 ≤ cosh x ^ 2 := by
    nlinarith [cosh_sq_sub_sinh_sq x,cos_le_one (π*s)]
  rw [neg_mul,← hx,exp_neg,← div_eq_mul_inv,div_div]
  rw [entropyP_form]
  have hd0 : 0 < β*(sinh x ^ 2 + cos (π*s)^2) := by positivity
  refine (div_le_div_of_nonneg_left (sub_nonneg.mpr hs.le)
    (mul_pos hβ hp) (mul_le_mul_of_nonneg_left he hβ.le)).trans ?_
  rw [div_le_div_iff₀ (mul_pos hβ hp) hd0]
  refine (mul_le_mul (cos_half_strip hs) (mul_le_mul_of_nonneg_left hd hβ.le) hd0.le hc.le).trans_eq ?_
  unfold x
  ring

end StationaryStates.Common
