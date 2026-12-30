import StationaryStates.Common.DriftLog

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
theorem quadratic_absorb (c u : ℝ) (hc : 0 < c) :
    u^2 ≤ 2/c^2 * exp (c * |u|) := by
  have h := pow_div_factorial_le_exp (c * |u|) (by positivity) 2
  rw [mul_pow,sq_abs] at h
  norm_num at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < c^2)]
  nlinarith

theorem drift_square_integrable (hβ : 0 < β) :
    Integrable (fun u => exp (-(π/β) * |u|)*(driftLogConstant β + u^2)) volume := by
  let c := π/(2*β)
  have hc : 0 < c := by unfold c;positivity
  have hk := driftLogConstant_pos hβ
  refine ((drift_exp_integrable c hc).mul_const (driftLogConstant β + 2/c^2)).mono'
    (show Continuous _ by fun_prop).aestronglyMeasurable ?_
  refine Eventually.of_forall fun u => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  have h : driftLogConstant β ≤ driftLogConstant β * exp (c * |u|) :=
    le_mul_of_one_le_right hk.le (one_le_exp_iff.mpr (by positivity))
  refine (mul_le_mul_of_nonneg_left (add_le_add h (quadratic_absorb c u hc)) (exp_pos _).le).trans_eq ?_
  rw [← add_mul,mul_left_comm,← exp_add,
    show -(π/β) * |u|+c * |u| = -c * |u| by unfold c;ring,mul_comm]

end StationaryStates.Common
