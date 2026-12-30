import StationaryStates.Common.UcpFluxDriftNorm
import StationaryStates.Common.FluxDrift

/-! Assemble the one-sided Lindblad estimate from the two finite-cost tests. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian)
    (ρ : Density ι) (hρ : ρ.mat.PosDef)

include hβ hS hρ

theorem flux_drift_energy (hk : FiniteDefectWeight β (kKernel β)) :
    hsNorm (halfDifference ρ (boxK β κ H S)) ≤
      fluxJumpBound β κ S * Real.sqrt (Fintype.card α : ℝ) * entropyKappa β (kKernel β) *
        Real.sqrt (entropyProduction (timePreGen β κ hκ H hH S) ρ
          (entropyX ρ.mat (boxGibbs β H hH).mat)) := by
  rw [lemma42b β κ hκ H hH S hS ρ]
  simp_rw [obs_integral_eq_l2]
  refine (hsNorm_sum_le _).trans ?_
  have h (a : α) := hsNorm_drift_integral (fun u => boxJump β κ u H (S a)) ρ (kKernel β)
    (boxJump_flux_bound β κ hκ H hH S a)
    (obs_l2_integrable (lemma42b_integrable β κ hκ H hH (S a) (hS a) ρ))
    (halfDifference_weight β κ hβ hκ H hH (S a) (hS a) ρ hρ _
      (fluxKernel_measurable β) hk).1
  refine (Finset.sum_le_sum (fun a _ => h a)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (lemma42a β κ hβ hκ H hH S hS ρ hρ _ (fluxKernel_measurable β) hk)
    (mul_nonneg zero_le_two (fluxJumpBound_nonneg β κ S))).trans_eq ?_
  ring

theorem flux_loss_of_cost (hw : FiniteDefectWeight β gaussianKernel)
    (hk : FiniteDefectWeight β (kKernel β)) (Y : Obs ι) (hy : Y.PosSemidef) :
    -(fluxConstant β κ S * hsNorm (Y * CFC.sqrt ρ.mat) *
      Real.sqrt (entropyProduction (timePreGen β κ hκ H hH S) ρ
        (entropyX ρ.mat (boxGibbs β H hH).mat))) ≤
      (Y * timePreGen β κ hκ H hH S ρ.mat).trace.re := by
  have hp := flux_pre_lower β κ hκ H hH S ρ Y hy
    (fun a => (halfDifference_weight β κ hβ hκ H hH (S a) (hS a) ρ hρ _
      fluxGaussian_measurable hw).1)
  have hu := mul_le_mul_of_nonneg_left
    (lemma42a β κ hβ hκ H hH S hS ρ hρ _ fluxGaussian_measurable hw)
    (fluxJumpBound_nonneg β κ S)
  have hv := flux_drift_energy β κ hβ hκ H hH S hS ρ hρ hk
  refine le_trans ?_ hp
  refine le_trans ?_ (mul_le_mul_of_nonpos_left (add_le_add hu hv)
    (neg_nonpos.mpr (mul_nonneg zero_le_two (hsNorm_nonneg _))))
  unfold fluxConstant
  exact le_of_eq (by ring)

end StationaryStates.Common
