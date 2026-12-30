import StationaryStates.Common.OrbitTestKernel
import StationaryStates.Common.EntropyRatio

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
theorem defectConstant_sq (β r : ℝ) :
    (defectConstant β r)^2 =
      2 * exp (9*β^2/16 + (2 * |r|+β)^2/2 - r^2) := by
  rw [defectConstant,sq_sqrt (by positivity)]

theorem entropyQ_cost (β δ r s : ℝ) (hβ : 0 < β) (hδ : |δ| = β) (hs : |s| < 1/2) :
    Integrable (fun u => ‖fKernel δ 1 (u-r)‖^2 / entropyQ β s u) volume ∧
      (∫ u, ‖fKernel δ 1 (u-r)‖^2 / entropyQ β s u) ≤ 4 * (defectConstant β r)^2 := by
  let C := 4 * exp (9*β^2/16-r^2)
  let b := 2 * |r|+β
  have h := entropyRatio_bound β δ r s
  have hi : Integrable (fun u => ‖fKernel δ 1 (u-r)‖^2 / entropyQ β s u) volume := by
    have hf := ((fKernel_integrable δ 1 one_pos).comp_sub_right r).norm.aestronglyMeasurable
    refine ((gaussianKernel_hasTilt b).const_mul C).mono'
      ((hf.aemeasurable.pow_const 2).div (entropyQ_integrable hβ hs).aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (entropyQ_pos hβ hs u).le)]
    exact h u hβ hδ hs
  refine ⟨hi,(integral_mono hi ((gaussianKernel_hasTilt b).const_mul C)
    (fun u => h u hβ hδ hs)).trans ?_⟩
  rw [integral_const_mul, ← tiltedMass]
  refine (mul_le_mul_of_nonneg_left (gaussianKernel_tiltedMass_le b)
    (by unfold C;positivity)).trans_eq ?_
  rw [defectConstant_sq, show 9*β^2/16 + (2 * |r|+β)^2/2 - r^2 =
    (9*β^2/16-r^2) + b^2/2 by unfold b; ring, exp_add]
  unfold C
  ring

end StationaryStates.Common
