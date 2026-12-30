import StationaryStates.Common.JumpDeltaAverage

/-! The two drift terms use the same difference of the actual box coefficients. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (hκ : 0 < κ) (H' H : Obs ι)
    (hH' : H'.IsHermitian) (hH : H.IsHermitian) (S : α → Obs ι)
    (s₀ : ℝ) (hS : ∑ a, ‖S a‖ ^ 2 ≤ s₀) (B b : ℝ) (hB : 0 ≤ B)
    (hJ : ∀ a s, ‖boxJump β κ s H' (S a) - boxJump β κ s H (S a)‖ ≤
      B * Real.exp (b * |s|) * ‖S a‖)
    (hw : HasTilt gaussianKernel b) (D : ℝ) (hD : 0 ≤ D)
    (hK : ‖boxK β κ H' S - boxK β κ H S‖ ≤ D)

include hS hB hJ hw hD hK in
theorem timeGen_delta_le :
    ‖(timeGen β κ hκ H' hH' S - timeGen β κ hκ H hH S).toContinuousLinearMap‖ ≤
      2 * kernelMass (fKernel β κ) * s₀ * B * tiltedMass gaussianKernel b + 2 * D := by
  have hs : 0 ≤ s₀ := (Finset.sum_nonneg fun a _ => sq_nonneg _).trans hS
  have hm := kernelMass_nonneg (fKernel β κ)
  have hw' := tiltedMass_nonneg gaussianKernel b
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro A
  let J := fun (G : Obs ι) (hG : G.IsHermitian) =>
    ∑ a, jumpAverage β κ hκ G hG (S a) A
  let K := fun (G : Obs ι) => boxK β κ G S
  change ‖(J H' hH' - (K H')ᴴ * A - A * K H') -
    (J H hH - (K H)ᴴ * A - A * K H)‖ ≤ _
  have hd : (J H' hH' - (K H')ᴴ * A - A * K H') -
      (J H hH - (K H)ᴴ * A - A * K H) =
      (J H' hH' - J H hH) - (K H' - K H)ᴴ * A - A * (K H' - K H) := by
    rw [Matrix.conjTranspose_sub, sub_mul, mul_sub]
    abel
  rw [hd]
  have hl : ‖(K H' - K H)ᴴ * A‖ ≤ D * ‖A‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  have hr : ‖A * (K H' - K H)‖ ≤ ‖A‖ * D :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hK (norm_nonneg _))
  have hj := sum_jumpAverage_delta_le β κ hκ H' H hH' hH S s₀ hS B b hB hJ hw A
  exact (norm_sub_le_of_le (norm_sub_le_of_le hj hl) hr).trans_eq (by ring)

end StationaryStates.Common
