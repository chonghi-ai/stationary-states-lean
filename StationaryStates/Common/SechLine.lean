import StationaryStates.Common.SechStrip
import StationaryStates.Common.SechTransform

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real Set
open Complex hiding exp log cos sin cosh sinh
variable {c y : ℝ}

theorem sechContour_diff (ν : ℝ) (z : ℂ) (hz : |z.im| < π/2) :
    DifferentiableAt ℂ (sechContour ν) z := by
  have hn := sechStrip_ne z hz
  unfold sechContour
  exact DifferentiableAt.div (by fun_prop) (by unfold Complex.cosh; fun_prop) hn

theorem sechContour_bound (ν x : ℝ) (hc : |c| < π/2) (hy : |y| ≤ |c|) :
    ‖sechContour ν (x+y*I)‖ ≤
      exp (-1 * |x|) * (2 * exp (|c| * |ν|) / cos c) := by
  have hn := sechStrip_denom hc x hy
  have cp := sechStrip_cos hc
  rw [sechContour,norm_div,Complex.norm_exp]
  refine (div_le_div_of_nonneg_left (exp_pos _).le (by positivity) hn).trans ?_
  refine (div_le_div_of_nonneg_right (b := exp (|c| * |ν|)) (exp_le_exp.mpr ?_) (by positivity)).trans_eq ?_
  · simp [Complex.mul_re]
    refine (le_abs_self _).trans ?_
    rw [abs_neg,abs_mul]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  · rw [neg_one_mul,Real.exp_neg]
    field_simp

theorem sechContour_integrable (ν : ℝ) (hc : |c| < π/2) :
    Integrable (fun x : ℝ => sechContour ν (x+c*I)) volume := by
  have hcont : Continuous (fun x : ℝ => sechContour ν (x+c*I)) := by
    refine continuous_iff_continuousAt.mpr fun x =>
      (sechContour_diff ν (x+c*I) (by simpa using hc)).continuousAt.comp
        (f := fun x : ℝ => (x : ℂ) + c * I) ?_
    fun_prop
  exact ((drift_exp_integrable 1 one_pos).mul_const _).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x => sechContour_bound ν x hc le_rfl)

end StationaryStates.Common
