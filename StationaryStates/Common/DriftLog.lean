import StationaryStates.Common.DriftInverse

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
def driftLogConstant (β : ℝ) : ℝ :=
  (sqrt (2*π))⁻¹ / 4 + driftTailConstant β +
    |log ((sqrt (2*π))⁻¹/4)| + β^2

theorem driftLogConstant_pos (hβ : 0 < β) : 0 < driftLogConstant β := by
  have := driftTailConstant_pos hβ
  unfold driftLogConstant
  positivity

theorem driftLog_bound (hβ : 0 < β) (u : ℝ) :
    log ((driftA β u + driftB β u)/driftA β u) ≤ driftLogConstant β + u^2 := by
  have ha := driftA_pos β u
  have hb := driftB_pos hβ u
  have he : driftA β u = (sqrt (2*π))⁻¹/4 * exp (-((|u|+β)^2)/2) := by
    rw [driftA,gaussianKernel,Complex.ofReal_re]
    ring
  have hA : driftA β u ≤ (sqrt (2*π))⁻¹/4 := by
    rw [he]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (|u|+β)]))
  have hB : driftB β u ≤ driftTailConstant β := by
    apply mul_le_of_le_one_right (driftTailConstant_pos hβ).le
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (abs_nonneg _))
  have hl := log_le_sub_one_of_pos (add_pos ha hb)
  rw [log_div (by positivity) ha.ne', he,log_mul (by positivity) (exp_pos _).ne',
    log_exp,driftLogConstant]
  rw [he] at hl hA
  nlinarith [neg_le_abs (log ((sqrt (2*π))⁻¹/4)),sq_nonneg (|u|-β),sq_abs u]

end StationaryStates.Common
