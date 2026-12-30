import StationaryStates.Common.TimeJumps

/-! Two complex-linear maps on all matrices, with their original Lebesgue formulas. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian) (S : α → Obs ι)

/-- A L363 and B L377. The constant drift is subtracted outside the sum. -/
def timeGen : Obs ι →ₗ[ℂ] Obs ι where
  toFun A := (∑ a, ∫ s, gaussianKernel s •
    ((boxJump β κ s H (S a))ᴴ * A * boxJump β κ s H (S a))) -
    (boxK β κ H S)ᴴ * A - A * boxK β κ H S
  map_add' A B := by
    simp only [mul_add, add_mul, smul_add, integral_add
      (boxJump_obs_integrable β κ hκ H hH _ A) (boxJump_obs_integrable β κ hκ H hH _ B),
      Finset.sum_add_distrib]
    abel
  map_smul' c A := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_comm (gaussianKernel _) c,
      integral_smul, smul_sub, Finset.smul_sum]

/-- A L510. Reversal of the drift factors is part of the definition. -/
def timePreGen : Obs ι →ₗ[ℂ] Obs ι where
  toFun ρ := (∑ a, ∫ s, gaussianKernel s •
    (boxJump β κ s H (S a) * ρ * (boxJump β κ s H (S a))ᴴ)) -
    boxK β κ H S * ρ - ρ * (boxK β κ H S)ᴴ
  map_add' ρ σ := by
    simp only [mul_add, add_mul, smul_add, integral_add
      (boxJump_pre_integrable β κ hκ H hH _ ρ) (boxJump_pre_integrable β κ hκ H hH _ σ),
      Finset.sum_add_distrib]
    abel
  map_smul' c ρ := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_comm (gaussianKernel _) c,
      integral_smul, smul_sub, Finset.smul_sum]

theorem timeGen_apply (A : Obs ι) :
    timeGen β κ hκ H hH S A =
      (∑ a, ∫ s, gaussianKernel s • ((boxJump β κ s H (S a))ᴴ * A * boxJump β κ s H (S a))) -
      (boxK β κ H S)ᴴ * A - A * boxK β κ H S := rfl

theorem timePreGen_apply (ρ : Obs ι) :
    timePreGen β κ hκ H hH S ρ =
      (∑ a, ∫ s, gaussianKernel s • (boxJump β κ s H (S a) * ρ * (boxJump β κ s H (S a))ᴴ)) -
      boxK β κ H S * ρ - ρ * (boxK β κ H S)ᴴ := rfl

end StationaryStates.Common
