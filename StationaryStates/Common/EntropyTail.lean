import StationaryStates.Common.EntropyFourier

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
theorem entropyP_exp_pi : 16 ≤ exp (2*π) := by
  have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  calc
    _ = (2:ℝ)^4 := by norm_num
    _ ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) he _
    _ = exp 4 := by rw [← exp_nat_mul]; norm_num
    _ ≤ _ := exp_le_exp.mpr (by linarith [two_le_pi])

theorem entropyP_tail (hβ : 0 < β) (hs : |s| < 1/2) (t : ℝ) (ht : β ≤ |t|) :
    entropyP β s t ≤ 4/β * exp (-(2*π/β) * |t|) := by
  let x := 2*π*t/β
  have hx : |x| = 2*π/β*|t| := by
    unfold x
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*π),abs_of_pos hβ]
    ring
  have he : 16 ≤ exp |x| := by
    refine entropyP_exp_pi.trans (exp_le_exp.mpr ?_)
    rw [hx,div_mul_eq_mul_div, le_div_iff₀ hβ]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have hg : exp |x| ≤ 2*cosh x := by
    rw [← cosh_abs,cosh_eq]
    linarith [exp_pos (-|x|)]
  have hb : cosh x ^ 2 ≤ 2*(sinh x ^ 2 + cos (π*s) ^ 2) := by
    nlinarith [cosh_sq_sub_sinh_sq x,sq_nonneg (cos (π*s))]
  have hc := sechStrip_cos (entropyAngle hs)
  have hd : 0 < β * (sinh x^2 + cos (π*s)^2) := by positivity
  rw [entropyP_form,neg_mul,← hx,exp_neg,← div_eq_mul_inv]
  apply (div_le_div_iff₀ hd (exp_pos _)).mpr
  rw [← mul_assoc,div_mul_cancel₀ _ hβ.ne']
  have hu := mul_le_mul_of_nonneg_right (cos_le_one (π*s)) (cosh_pos x).le
  exact (mul_le_mul hu hg (exp_pos _).le (by have := cosh_pos x; positivity)).trans
    (by nlinarith)

end StationaryStates.Common
