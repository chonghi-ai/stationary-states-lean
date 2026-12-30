import StationaryStates.Common.EntropyEnvelope
import StationaryStates.Common.EntropyConvolution

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
theorem gaussianKernel_re_pos (u : ℝ) : 0 < (gaussianKernel u).re := by
  rw [gaussianKernel,Complex.ofReal_re]
  positivity

theorem gaussianKernel_re_le {u v : ℝ} (h : |v| ≤ |u|) :
    (gaussianKernel u).re ≤ (gaussianKernel v).re := by
  rw [gaussianKernel,gaussianKernel,Complex.ofReal_re,Complex.ofReal_re]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  linarith [sq_le_sq.mpr h]

theorem entropyQ_integrand (hβ : 0 < β) (hs : |s| < 1/2) (u : ℝ) :
    Integrable (fun t => (gaussianKernel (u-t)).re * entropyP β s t) volume := by
  have hc : Continuous (fun t => (gaussianKernel (u-t)).re) := by
    simp only [gaussianKernel,Complex.ofReal_re]
    fun_prop
  refine ((entropyP_integrable hβ hs).const_mul (gaussianKernel 0).re).mono'
    (hc.mul (entropyP_continuous hβ hs)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_pos (gaussianKernel_re_pos _) (entropyP_pos hβ hs _)).le]
  exact mul_le_mul_of_nonneg_right (gaussianKernel_re_le (by simp)) (entropyP_pos hβ hs t).le

theorem entropyQ_local_bound (hβ : 0 < β) (hs : |s| < 1/2) (u t : ℝ) :
    (gaussianKernel (|u|+β)).re * entropyP β s t ≤
      (gaussianKernel (u-t)).re * entropyP β s t +
      (gaussianKernel (|u|+β)).re * entropyEnvelope β t := by
  rcases le_total |t| β with h|h
  · have hb : |u-t| ≤ |(|u|+β)| :=
      (abs_sub u t).trans ((add_le_add_right h _).trans (le_abs_self _))
    have ht : 0 ≤ entropyEnvelope β t := by unfold entropyEnvelope; positivity
    exact (mul_le_mul_of_nonneg_right (gaussianKernel_re_le hb) (entropyP_pos hβ hs t).le).trans
      (le_add_of_nonneg_right (mul_nonneg (gaussianKernel_re_pos _).le ht))
  · exact (mul_le_mul_of_nonneg_left (entropyEnvelope_tail hβ hs t h)
      (gaussianKernel_re_pos _).le).trans (le_add_of_nonneg_left
        (mul_nonneg (gaussianKernel_re_pos _).le (entropyP_pos hβ hs t).le))

end StationaryStates.Common
