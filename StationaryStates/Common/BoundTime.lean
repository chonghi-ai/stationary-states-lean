import StationaryStates.Common.BoundDrift

/-! The induced map norm uses the matrix C* norm on domain and codomain. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
variable (S : α → Obs ι) (s₀ : ℝ) (hS : ∑ a, ‖S a‖ ^ 2 ≤ s₀)
include hS

theorem timeGen_norm_le (A : Obs ι) :
    ‖timeGen β κ hκ H hH S A‖ ≤ (1 + 2 * kernelMass (kKernel β)) * jumpBudget β κ s₀ * ‖A‖ := by
  let K := boxK β κ H S
  let b := kernelMass (kKernel β) * jumpBudget β κ s₀
  have hK : ‖K‖ ≤ b := boxK_norm_le β κ hκ H hH S s₀ hS
  have hl : ‖Kᴴ * A‖ ≤ b * ‖A‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  have hr : ‖A * K‖ ≤ ‖A‖ * b :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hK (norm_nonneg _))
  have hj := sum_jumpAverage_norm_le β κ hκ H hH S s₀ hS A
  refine (norm_sub_le_of_le (norm_sub_le_of_le hj hl) hr).trans ?_
  dsimp only [b]
  exact le_of_eq (by ring)

theorem timeGen_opNorm_le :
    ‖(timeGen β κ hκ H hH S).toContinuousLinearMap‖ ≤
      (1 + 2 * kernelMass (kKernel β)) * jumpBudget β κ s₀ := by
  have hs : 0 ≤ s₀ := (Finset.sum_nonneg fun a _ => sq_nonneg _).trans hS
  have hk := kernelMass_nonneg (kKernel β)
  exact ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (jumpBudget_nonneg β κ hs))
    (timeGen_norm_le β κ hκ H hH S s₀ hS)

end StationaryStates.Common
