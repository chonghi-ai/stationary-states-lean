import StationaryStates.Common.GaussianGenerator
import StationaryStates.Common.PairIntegral

/-! Finite-box detailed balance for the Gaussian integral generator.
Transfer the homogeneous identities under the integral. Use the averaged
drift relation only for the unit, hence for stationarity. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.Elementwise

variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
variable (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι)

/-- Bilinear trace duality on the full complex matrix algebra. -/
theorem energyGen_dual :
    IsTraceDual (energyGen β κ E F) (energyPreGen β κ E F) := by
  intro ρ A
  simp only [energyGen, energyPreGen, LinearMap.coe_mk, AddHom.coe_mk]
  rw [trace_integral_mul (energyPreGen_integrable β κ E F ρ),
    trace_mul_integral (energyGen_integrable β κ E F A)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s =>
    genMap_dual (fun a => energyJump β κ s E (F a)) (energyK β κ E F) ρ A)

/-- Only the averaged jump squares cancel the total drift. -/
theorem energyGen_one : energyGen β κ E F 1 = 0 := by
  rw [energyGen_apply]
  simp only [Matrix.mul_one, Matrix.one_mul]
  rw [← energyK_gaussian_average, add_sub_cancel_right, sub_self]

variable [Nonempty ι] (hF : ∀ a, (F a).IsHermitian)
include hF

/-- A L499 and B L1829 with the positive square root of the normalized Gibbs state. -/
theorem energyPreGen_sandwich (A : Obs ι) :
    let S := CFC.sqrt (energyGibbs β E).mat
    energyPreGen β κ E F (S * A * S) = S * energyGen β κ E F A * S := by
  intro S
  simp only [energyGen, energyPreGen, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sandwich_integral (energyGen_integrable β κ E F A)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  exact preGenMap_sandwich (V := fun a => energyJump β κ s E (F a)) (energyGibbs β E)
    (fun a => energyJump_balance β κ s E (F a) (hF a)) (energyK_balance β κ E F) A

/-- Specialize the intertwining to the unit after averaging. -/
theorem energyPreGen_stationary :
    energyPreGen β κ E F (energyGibbs β E).mat = 0 := by
  have h := energyPreGen_sandwich β κ E F hF 1
  dsimp only at h
  rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self _ (energyGibbs β E).positive.nonneg,
    energyGen_one, Matrix.mul_zero, Matrix.zero_mul] at h
  exact h

/-- KMS symmetry, conjugate linear in the first slot. -/
theorem energyGen_kms :
    IsKMSAdjoint (energyGibbs β E) (energyGen β κ E F) (energyGen β κ E F) := by
  intro X Y
  simp only [energyGen, LinearMap.coe_mk, AddHom.coe_mk]
  rw [kmsForm_integral_right (energyGen_integrable β κ E F Y),
    kmsForm_integral_left (energyGen_integrable β κ E F X)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  exact genMap_kms (V := fun a => energyJump β κ s E (F a)) (energyGibbs β E)
    (fun a => energyJump_balance β κ s E (F a) (hF a)) (energyK_balance β κ E F) X Y

end StationaryStates.Common
