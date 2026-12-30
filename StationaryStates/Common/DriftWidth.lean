import StationaryStates.Batch52

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
def driftWidth (β : ℝ) : ℝ := 3*π/(2*β)

theorem driftWidth_pos (hβ : 0 < β) : 0 < driftWidth β := by
  unfold driftWidth
  positivity

theorem driftWide_ratio (z : ℂ) (hz : |z.im| ≤ 3*π/4) :
    1 ≤ sqrt 2 * ‖1 + Complex.exp z‖ := by
  have h : -(sqrt 2/2) ≤ cos z.im := by
    rw [← cos_abs z.im, ← cos_pi_div_four, ← cos_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) (by linarith)
  have hs : ‖1 + Complex.exp z‖^2 ≥ 1/2 := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one,
      Complex.normSq_eq_norm_sq,Complex.norm_exp,one_mul,Complex.conj_re, Complex.exp_re]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2), sq_nonneg (exp z.re - sqrt 2/2),
      mul_le_mul_of_nonneg_left h (exp_pos z.re).le]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤2)]
  linarith

theorem driftWide_denom (hβ : 0 < β) (z : ℂ) (hz : |z.im| ≤ driftWidth β) :
    1 ≤ sqrt 2 * ‖1 + Complex.exp (β*z/2)‖ := by
  apply driftWide_ratio
  rw [← Complex.ofReal_ofNat 2, Complex.div_ofReal_im, Complex.im_ofReal_mul, abs_div,
    abs_mul,abs_of_pos hβ,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz hβ.le)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold driftWidth
  field_simp
  ring

end StationaryStates.Common
