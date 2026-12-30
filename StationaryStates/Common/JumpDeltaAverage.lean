import StationaryStates.Common.JumpDeltaX

/-! Integrate the jump difference against the actual Gaussian density.
The coefficient of a single label is quadratic in the input matrix. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (hκ : 0 < κ) (H' H : Obs ι)
    (hH' : H'.IsHermitian) (hH : H.IsHermitian) (S : α → Obs ι)
    (s₀ : ℝ) (hS : ∑ a, ‖S a‖ ^ 2 ≤ s₀) (B b : ℝ) (hB : 0 ≤ B)
    (hJ : ∀ a s, ‖boxJump β κ s H' (S a) - boxJump β κ s H (S a)‖ ≤
      B * Real.exp (b * |s|) * ‖S a‖)
    (hw : HasTilt gaussianKernel b)

omit [Fintype α] in
include hJ hw in
theorem jumpAverage_delta_le (a : α) (A : Obs ι) :
    ‖jumpAverage β κ hκ H' hH' (S a) A - jumpAverage β κ hκ H hH (S a) A‖ ≤
      2 * kernelMass (fKernel β κ) * ‖S a‖ ^ 2 * B * tiltedMass gaussianKernel b * ‖A‖ := by
  let J := fun (G : Obs ι) (s : ℝ) => boxJump β κ s G (S a)
  let F := fun (G : Obs ι) (s : ℝ) => gaussianKernel s • ((J G s)ᴴ * A * J G s)
  let C := 2 * kernelMass (fKernel β κ) * ‖S a‖ ^ 2 * B * ‖A‖
  have hF (G : Obs ι) (hG : G.IsHermitian) : Integrable (F G) volume :=
    obs_l2_integrable (boxJump_obs_integrable β κ hκ G hG (S a) A)
  have hj (G : Obs ι) (hG : G.IsHermitian) :
      jumpAverage β κ hκ G hG (S a) A = ∫ s, F G s :=
    obs_integral_eq_l2 (F G)
  rw [hj H' hH', hj H hH, ← integral_sub (hF H' hH') (hF H hH)]
  calc
    _ ≤ ∫ s, ‖F H' s - F H s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, ‖gaussianKernel s‖ * Real.exp (b * |s|) * C := by
      unfold HasTilt at hw
      refine integral_mono ((hF H' hH').sub (hF H hH)).norm (hw.mul_const C) ?_
      intro s
      dsimp only [F, J]
      rw [← smul_sub, norm_smul]
      have h := jumpSandwich_delta_le (boxJump_norm_le β κ hκ H' hH' s (S a))
        (boxJump_norm_le β κ hκ H hH s (S a)) (hJ a s) A
      refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
      dsimp only [C]
      ring
    _ = _ := by
      rw [integral_mul_const]
      change tiltedMass gaussianKernel b * C = _
      dsimp only [C]
      ring

include hS hB hJ hw in
theorem sum_jumpAverage_delta_le (A : Obs ι) :
    ‖(∑ a, jumpAverage β κ hκ H' hH' (S a) A) -
      (∑ a, jumpAverage β κ hκ H hH (S a) A)‖ ≤
        2 * kernelMass (fKernel β κ) * s₀ * B * tiltedMass gaussianKernel b * ‖A‖ := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, 2 * kernelMass (fKernel β κ) * ‖S a‖ ^ 2 * B * tiltedMass gaussianKernel b * ‖A‖ :=
      Finset.sum_le_sum fun a _ => jumpAverage_delta_le β κ hκ H' H hH' hH S B b hJ hw a A
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS
          (mul_nonneg (by norm_num) (kernelMass_nonneg _))) hB)
        (tiltedMass_nonneg _ _)) (norm_nonneg _)

end StationaryStates.Common
