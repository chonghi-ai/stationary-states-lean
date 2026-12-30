import StationaryStates.Common.DriftDecay
import StationaryStates.Common.DriftSquare

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
def driftCostLimit (β u : ℝ) : ℝ :=
  (4 * driftPrefactor β ^ 2 / driftTailConstant β) *
    (exp (-(π/β) * |u|)*(driftLogConstant β + u^2))

theorem driftCostLimit_integrable (hβ : 0 < β) : Integrable (driftCostLimit β) volume :=
  (drift_square_integrable hβ).const_mul _

theorem driftCostLimit_bound (hβ : 0 < β) (u : ℝ) :
    ‖kKernel β u‖^2 * (∫ s in Set.Ioo (-(1/2):ℝ) (1/2), 1 / entropyQ β s u)
      ≤ driftCostLimit β u := by
  have hi := (drift_inverse_bound hβ u).2
  have hA := driftA_pos β u
  have hB := driftB_pos hβ u
  have hC := driftTailConstant_pos hβ
  have hD := driftLogConstant_pos hβ
  refine (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (driftLog_bound hβ u)
    (by positivity : 0 ≤ 4 / driftB β u)) (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (kKernel_wide_decay β hβ u) 2)
    (by positivity : 0 ≤ 4 / driftB β u * (driftLogConstant β + u^2))).trans_eq ?_
  have he : exp (-driftWidth β * |u|)^2 = exp (-(π/β) * |u|)*exp (-(2*π/β) * |u|) := by
    rw [sq,← exp_add,← exp_add]
    congr 1
    unfold driftWidth
    ring
  rw [mul_pow,he,driftB,driftCostLimit]
  field_simp

end StationaryStates.Common
