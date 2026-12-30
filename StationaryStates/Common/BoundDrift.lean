import StationaryStates.Common.BoundJump

/-! Bounds for X, its Gaussian average R, and the drift K used by both manuscripts. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
variable (S : α → Obs ι) (s₀ : ℝ) (hS : ∑ a, ‖S a‖ ^ 2 ≤ s₀)
include hκ hH hS

theorem boxX_norm_le : ‖boxX β κ H S‖ ≤ jumpBudget β κ s₀ := by
  rw [boxX]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, kernelMass (fKernel β κ) ^ 2 * ‖S a‖ ^ 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq]
      exact boxJump_square_le β κ hκ H hH 0 (S a)
    _ ≤ _ := by
      rw [← Finset.mul_sum, jumpBudget]
      exact mul_le_mul_of_nonneg_left hS (sq_nonneg _)

theorem boxR_norm_le : ‖boxR β κ H S‖ ≤ jumpBudget β κ s₀ := by
  refine (boxAverage_norm_le H hH gaussianKernel gaussianKernel_integrable (boxX β κ H S)).trans ?_
  rw [kernelMass_gaussianKernel, one_mul]
  exact boxX_norm_le β κ hκ H hH S s₀ hS

theorem boxK_norm_le :
    ‖boxK β κ H S‖ ≤ kernelMass (kKernel β) * jumpBudget β κ s₀ := by
  refine (boxAverage_norm_le H hH (kKernel β) (kKernel_integrable β) (boxX β κ H S)).trans ?_
  exact mul_le_mul_of_nonneg_left (boxX_norm_le β κ hκ H hH S s₀ hS) (kernelMass_nonneg _)

end StationaryStates.Common
