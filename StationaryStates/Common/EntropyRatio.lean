import StationaryStates.Common.EntropyLower

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
theorem entropyRatio (β δ r u : ℝ) (hδ : |δ| = β) :
    ‖fKernel δ 1 (u-r)‖^2 / ((gaussianKernel (|u|+β)).re / 4) =
      (4 * exp (9*β^2/16-r^2)) * (‖gaussianKernel u‖ * exp (2*r*u+β * |u|)) := by
  have hd : δ^2 = β^2 := by rw [← hδ, sq_abs]
  rw [div_eq_iff (div_pos (gaussianKernel_re_pos _) (by norm_num : (0:ℝ)<4)).ne',
    fKernel_norm _ _ one_pos,gaussianKernel,gaussianKernel,Complex.ofReal_re,
    Complex.norm_of_nonneg (by positivity),hd,one_pow,one_mul,mul_one,one_mul]
  let a := (sqrt (2*π))⁻¹
  calc
    _ = a^2 * exp (β^2/32 + -(u-r)^2/2 + (β^2/32 + -(u-r)^2/2)) := by
      unfold a
      rw [exp_add,exp_add]
      ring
    _ = a^2 * exp (9*β^2/16-r^2 + (-(u^2)/2 + (2*r*u+β * |u|)) + -((|u|+β)^2)/2) := by
      congr 2
      linear_combination (1/2)*sq_abs u
    _ = _ := by
      unfold a
      rw [exp_add,exp_add,exp_add (-(u^2)/2)]
      ring

theorem entropyRatio_bound (β δ r s u : ℝ) (hβ : 0 < β) (hδ : |δ| = β) (hs : |s| < 1/2) :
    ‖fKernel δ 1 (u-r)‖^2 / entropyQ β s u ≤
      (4 * exp (9*β^2/16-r^2)) * (‖gaussianKernel u‖ * exp ((2 * |r|+β) * |u|)) := by
  refine (div_le_div_of_nonneg_left (sq_nonneg _) (div_pos (gaussianKernel_re_pos _)
    (by norm_num)) (entropyQ_lower hβ hs u)).trans ?_
  rw [entropyRatio β δ r u hδ,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply exp_le_exp.mpr
  have h := le_abs_self (r*u)
  rw [abs_mul] at h
  linarith

end StationaryStates.Common
