import StationaryStates.Common.UcpKmsJump

/-! A v5 §4. Construct the shifted drift from the shifted jumps. The finite
stationarity identity fixes its action after multiplication by γ. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

def boxShiftK (S : α → Obs ι) : Obs ι :=
  (∑ a, ∫ s, gaussianKernel s •
    (boxJump (-3*β) κ s H (S a) * (boxJump β κ s H (S a))ᴴ)) - (boxK β κ H S)ᴴ

include hκ hH

theorem boxShiftK_integrable (A : Obs ι) :
    Integrable (fun s => gaussianKernel s •
      (boxJump (-3*β) κ s H A * (boxJump β κ s H A)ᴴ)) volume := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact (integrable_zero ℝ (Obs ι) volume).congr (Filter.Eventually.of_forall fun _ =>
      Subsingleton.elim _ _)
  let γ := (boxGibbs β H hH).mat
  let e := (LinearMap.mulLeft ℝ γ⁻¹).toContinuousLinearMap
  have hu : IsUnit γ.det := (Matrix.isUnit_iff_isUnit_det _).mp (boxGibbs_faithful β H hH).isUnit
  refine (e.integrable_comp (boxJump_pre_integrable β κ hκ H hH A γ)).congr ?_
  refine Filter.Eventually.of_forall fun s => ?_
  change γ⁻¹ * (gaussianKernel s • (boxJump β κ s H A * γ * (boxJump β κ s H A)ᴴ)) = _
  have hγ : γ * boxJump (-3*β) κ s H A = boxJump β κ s H A * γ :=
    boxJump_gibbs_shift β κ hκ H hH A s
  rw [← hγ, Matrix.mul_smul, Matrix.mul_assoc γ, Matrix.nonsing_inv_mul_cancel_left _ _ hu]

variable [Nonempty ι]

theorem boxShiftK_product (A : Obs ι) :
    let γ := (boxGibbs β H hH).mat
    γ * (∫ s, gaussianKernel s • (boxJump (-3*β) κ s H A * (boxJump β κ s H A)ᴴ)) =
      ∫ s, gaussianKernel s • (boxJump β κ s H A * γ * (boxJump β κ s H A)ᴴ) := by
  intro γ
  let e := (LinearMap.mulLeft ℝ γ).toContinuousLinearMap
  refine (e.integral_comp_comm (boxShiftK_integrable β κ hκ H hH A)).symm.trans ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun s => ?_
  change γ * (gaussianKernel s • (boxJump (-3*β) κ s H A * (boxJump β κ s H A)ᴴ)) = _
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, boxJump_gibbs_shift β κ hκ H hH]

theorem boxK_gibbs_shift (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian) :
    (boxGibbs β H hH).mat * boxShiftK β κ H S = boxK β κ H S * (boxGibbs β H hH).mat := by
  have ht := timePreGen_stationary β κ hκ H hH S hS
  rw [timePreGen_apply, sub_eq_zero] at ht
  simp only [boxShiftK, Matrix.mul_sub, Matrix.mul_sum, boxShiftK_product β κ hκ H hH]
  rw [← ht]
  abel

end StationaryStates.Common
