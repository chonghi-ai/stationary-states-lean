import StationaryStates.Common.GaussianDensity

/-! Individual weighted jumps in the original frame and their integrals
after changing to an arbitrary diagonalizing frame. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

include hκ hH in
theorem boxJump_obs_integrable (S A : Obs ι) :
    Integrable (fun s => gaussianKernel s •
      ((boxJump β κ s H S)ᴴ * A * boxJump β κ s H S)) volume := by
  apply gaussianKernel_smul_integrable
  apply (basisChange_integrable_iff hH.eigenvectorUnitary).mp
  simp only [map_mul, basisChange_adjoint, boxJump_basis β κ hκ _ H hH _ _ (box_diagonal H hH)]
  exact energyJump_obs_integrable _ _ _ _ _

include hκ hH in
theorem boxJump_pre_integrable (S ρ : Obs ι) :
    Integrable (fun s => gaussianKernel s •
      (boxJump β κ s H S * ρ * (boxJump β κ s H S)ᴴ)) volume := by
  apply gaussianKernel_smul_integrable
  apply (basisChange_integrable_iff hH.eigenvectorUnitary).mp
  simp only [map_mul, basisChange_adjoint, boxJump_basis β κ hκ _ H hH _ _ (box_diagonal H hH)]
  exact energyJump_pre_integrable _ _ _ _ _

variable (E : ι → ℝ) (U : unitary (Obs ι))
variable (hd : basisChange U H = diagonal (fun i => (E i : ℂ)))
include hκ hH hd

theorem boxJump_obs_integral_basis (S A : Obs ι) :
    basisChange U (∫ s, gaussianKernel s •
      ((boxJump β κ s H S)ᴴ * A * boxJump β κ s H S)) =
    ∫ s, (energyJump β κ s E (basisChange U S))ᴴ * basisChange U A *
      energyJump β κ s E (basisChange U S) ∂gaussianReal 0 1 := by
  rw [basisChange_integral U (boxJump_obs_integrable β κ hκ H hH S A),
    ← gaussianKernel_smul_integral]
  simp only [map_smul, map_mul, basisChange_adjoint, boxJump_basis β κ hκ _ H hH E U hd]

theorem boxJump_pre_integral_basis (S ρ : Obs ι) :
    basisChange U (∫ s, gaussianKernel s •
      (boxJump β κ s H S * ρ * (boxJump β κ s H S)ᴴ)) =
    ∫ s, energyJump β κ s E (basisChange U S) * basisChange U ρ *
      (energyJump β κ s E (basisChange U S))ᴴ ∂gaussianReal 0 1 := by
  rw [basisChange_integral U (boxJump_pre_integrable β κ hκ H hH S ρ),
    ← gaussianKernel_smul_integral]
  simp only [map_smul, map_mul, basisChange_adjoint, boxJump_basis β κ hκ _ H hH E U hd]

end StationaryStates.Common
