import StationaryStates.Common.UcpFluxIntegral

/-! B Proposition 4.4 before estimating the half drift. The operator-norm
bound needs neither detailed balance nor faithfulness of the input density. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The π-norm takes the maximum of the coupling norms and is zero for an empty family. -/
def fluxJumpBound (β κ : ℝ) (S : α → Obs ι) : ℝ := kernelMass (fKernel β κ) * ‖S‖

def fluxConstant (β κ : ℝ) (S : α → Obs ι) : ℝ :=
  fluxJumpBound β κ S * Real.sqrt (Fintype.card α : ℝ) *
    (entropyKappa β gaussianKernel + 2 * entropyKappa β (kKernel β))

theorem fluxJumpBound_nonneg (β κ : ℝ) (S : α → Obs ι) : 0 ≤ fluxJumpBound β κ S :=
  mul_nonneg (kernelMass_nonneg _) (norm_nonneg _)

theorem fluxConstant_nonneg (β κ : ℝ) (S : α → Obs ι) : 0 ≤ fluxConstant β κ S := by
  have h := fluxJumpBound_nonneg β κ S
  unfold fluxConstant entropyKappa
  positivity

variable (β κ : ℝ) (hκ : 0 < κ)
  (H : Obs ι) (hH : H.IsHermitian) (S : α → Obs ι) (ρ : Density ι) (Y : Obs ι)
  (hy : Y.PosSemidef)

include hκ hH in
theorem boxJump_flux_bound (a : α) (u : ℝ) :
    ‖boxJump β κ u H (S a)‖ ≤ fluxJumpBound β κ S :=
  (boxJump_norm_le β κ hκ H hH u (S a)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm S a) (kernelMass_nonneg _))

include hy

theorem flux_drift_lower :
    -(2 * ‖boxK β κ H S‖ * hsNorm (Y * CFC.sqrt ρ.mat)) ≤
      (Y * timePreGen β κ hκ H hH S ρ.mat).trace.re := by
  change _ ≤ fluxTest Y _
  rw [timePreGen_apply,map_sub,map_sub,map_sum]
  have hg := Finset.sum_nonneg (s := Finset.univ)
    (fun a _ => fluxTest_gain β κ hκ H hH (S a) ρ Y hy)
  simp_rw [← obs_integral_eq_l2] at hg
  linarith only [hg,fluxTest_drift ρ Y (boxK β κ H S) hy.isHermitian]

theorem flux_pre_lower
    (hf : ∀ a, Integrable (fun u => ‖gaussianKernel u‖ *
      hsNorm (halfDifference ρ (boxJump β κ u H (S a)))) volume) :
    -(2 * hsNorm (Y * CFC.sqrt ρ.mat)) *
      (fluxJumpBound β κ S *
        (∑ a, ∫ u, ‖gaussianKernel u‖ * hsNorm (halfDifference ρ (boxJump β κ u H (S a)))) +
      hsNorm (halfDifference ρ (boxK β κ H S))) ≤ (Y * timePreGen β κ hκ H hH S ρ.mat).trace.re := by
  change _ ≤ fluxTest Y _
  rw [halfDefect_predual,map_add,map_sub,map_sum]
  have hg := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    fluxTest_halfIntegral β κ hκ H hH (S a) ρ Y hy (boxJump_flux_bound β κ hκ H hH S a) (hf a))
  rw [← Finset.mul_sum] at hg
  simp_rw [obs_integral_eq_l2]
  linarith only [hg,fluxTest_halfDrift ρ Y (boxK β κ H S) hy.isHermitian]

end StationaryStates.Common
