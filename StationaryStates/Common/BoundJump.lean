import StationaryStates.Common.L2Average

/-! The Gaussian jump map in the original time frame, with an operator-norm estimate. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-- Absolute mass of the complex-valued Gaussian kernel. -/
theorem kernelMass_gaussianKernel : kernelMass gaussianKernel = 1 := by
  have he : (fun s => ‖gaussianKernel s‖) = gaussianPDFReal 0 1 := by
    funext s
    have hs : gaussianKernel s = ((gaussianPDFReal 0 1 s : ℝ) : ℂ) := by
      simp only [gaussianKernel, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [hs, Complex.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 s)]
  rw [kernelMass, he]
  exact integral_gaussianPDFReal_eq_one 0 one_ne_zero

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

include hκ hH in
theorem boxJump_square_le (s : ℝ) (V : Obs ι) :
    ‖boxJump β κ s H V‖ ^ 2 ≤ kernelMass (fKernel β κ) ^ 2 * ‖V‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (boxJump_norm_le β κ hκ H hH s V) _

/-- The norm estimate applies before summing over the jump labels. -/
theorem jumpAverage_norm_le (V A : Obs ι) :
    ‖jumpAverage β κ hκ H hH V A‖ ≤ kernelMass (fKernel β κ) ^ 2 * ‖V‖ ^ 2 * ‖A‖ := by
  let W := fun s => boxJump β κ s H V
  let F := fun s => gaussianKernel s • ((W s)ᴴ * A * W s)
  let b := kernelMass (fKernel β κ) ^ 2 * ‖V‖ ^ 2 * ‖A‖
  have hF : Integrable F volume :=
    obs_l2_integrable (boxJump_obs_integrable β κ hκ H hH V A)
  calc
    _ ≤ ∫ s, ‖F s‖ := norm_obs_integral_le F
    _ ≤ ∫ s, ‖gaussianKernel s‖ * b := by
      refine integral_mono hF.norm (gaussianKernel_integrable.norm.mul_const b) ?_
      intro s
      dsimp only [F]
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc
        _ ≤ ‖(W s)ᴴ * A‖ * ‖W s‖ := norm_mul_le _ _
        _ ≤ ‖(W s)ᴴ‖ * ‖A‖ * ‖W s‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ = ‖W s‖ ^ 2 * ‖A‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring
        _ ≤ b := mul_le_mul_of_nonneg_right
          (boxJump_square_le β κ hκ H hH s V) (norm_nonneg _)
    _ = _ := by
      rw [integral_mul_const]
      change kernelMass gaussianKernel * b = b
      rw [kernelMass_gaussianKernel, one_mul]

variable (S : α → Obs ι) (s₀ : ℝ) (hS : ∑ a, ‖S a‖ ^ 2 ≤ s₀)

include hS in
theorem sum_jumpAverage_norm_le (A : Obs ι) :
    ‖∑ a, jumpAverage β κ hκ H hH (S a) A‖ ≤ jumpBudget β κ s₀ * ‖A‖ := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, kernelMass (fKernel β κ) ^ 2 * ‖S a‖ ^ 2 * ‖A‖ :=
      Finset.sum_le_sum fun a _ => jumpAverage_norm_le β κ hκ H hH _ _
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, jumpBudget]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (sq_nonneg _)) (norm_nonneg _)

end StationaryStates.Common
