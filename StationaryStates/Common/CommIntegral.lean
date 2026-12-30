import StationaryStates.Batch10

/-! Each commutator square is integrable. The four terms use only
jump integrability and multiplication by constant matrices. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι]

theorem energyComm_integrable (β κ : ℝ) (E : ι → ℝ) (B A : Obs ι) :
    Integrable (fun s : ℝ =>
      (A * energyJump β κ s E B - energyJump β κ s E B * A)ᴴ *
      (A * energyJump β κ s E B - energyJump β κ s E B * A)) (gaussianReal 0 1) := by
  classical
  let L := (LinearMap.mulLeft ℝ Aᴴ).toContinuousLinearMap
  let R := (LinearMap.mulRight ℝ A).toContinuousLinearMap
  have h₁ := energyJump_obs_integrable β κ E B (Aᴴ * A)
  have h₂ := R.integrable_comp (energyJump_obs_integrable β κ E B Aᴴ)
  have h₃ := L.integrable_comp (energyJump_obs_integrable β κ E B A)
  have h₄ := R.integrable_comp (L.integrable_comp (energyJump_square_integrable β κ E B))
  refine (((h₁.sub h₂).sub h₃).add h₄).congr (Filter.Eventually.of_forall fun s => ?_)
  let V := energyJump β κ s E B
  change Vᴴ * (Aᴴ * A) * V - Vᴴ * Aᴴ * V * A - Aᴴ * (Vᴴ * A * V) +
    Aᴴ * (Vᴴ * V) * A = (A * V - V * A)ᴴ * (A * V - V * A)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, sub_mul, mul_sub,
    Matrix.mul_assoc]
  abel

end StationaryStates.Common
