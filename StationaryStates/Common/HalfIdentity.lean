import StationaryStates.Common.HalfDifference

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.Elementwise
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open MeasureTheory
variable {α : Type} [Fintype α] (β κ : ℝ) (hκ : 0 < κ)
    (H : Obs ι) (hH : H.IsHermitian) (S : α → Obs ι)
    (ρ : Density ι)

include hκ hH in
theorem halfJump_integral (A : Obs ι) :
    (∫ s, gaussianKernel s • halfJump ρ (boxJump β κ s H A)) =
      (∫ s, gaussianKernel s • (boxJump β κ s H A * ρ.mat * (boxJump β κ s H A)ᴴ)) -
      CFC.sqrt ρ.mat * (∫ s, gaussianKernel s • ((boxJump β κ s H A)ᴴ * boxJump β κ s H A)) *
        CFC.sqrt ρ.mat := by
  let Q := CFC.sqrt ρ.mat
  let e := ((LinearMap.mulRight ℝ Q).comp (LinearMap.mulLeft ℝ Q)).toContinuousLinearMap
  have hu := boxJump_obs_integrable β κ hκ H hH A 1
  simp only [Matrix.mul_one] at hu
  have hw := e.integrable_comp hu
  change Integrable (fun s => CFC.sqrt ρ.mat * (gaussianKernel s •
    ((boxJump β κ s H A)ᴴ * boxJump β κ s H A)) * CFC.sqrt ρ.mat) volume at hw
  rw [sandwich_integral hu, ← integral_sub (boxJump_pre_integrable β κ hκ H hH A ρ.mat) hw]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  simp only [halfJump_eq,smul_sub,Matrix.mul_smul,Matrix.smul_mul]

/- B Lemma 4.1. This identity also holds at singular input states. -/
theorem halfDefect_predual :
    timePreGen β κ hκ H hH S ρ.mat =
      (∑ a, ∫ s, gaussianKernel s • halfJump ρ (boxJump β κ s H (S a))) -
        halfDifference ρ (boxK β κ H S) * CFC.sqrt ρ.mat +
        CFC.sqrt ρ.mat * halfDifference ρ (boxK β κ H S) := by
  simp_rw [halfJump_integral β κ hκ H hH]
  rw [timePreGen_apply,Finset.sum_sub_distrib,← Matrix.sum_mul,← Matrix.mul_sum,
    ← boxR_jump_integral β κ hκ H hH S,← boxK_add_adjoint β κ hκ H hH S,
    sub_sub,halfDrift_eq]
  abel

end StationaryStates.Common
