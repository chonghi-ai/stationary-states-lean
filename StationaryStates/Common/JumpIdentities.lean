import StationaryStates.Common.JumpNorm
import StationaryStates.Common.JumpFourier

/-! The norm in L¹ and a sign check at opposite nonzero frequencies. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory

theorem fKernel_L1_norm (β κ : ℝ) (hκ : 0 < κ) :
    ‖(fKernel_integrable β κ hκ).toL1 (fKernel β κ)‖ = Real.exp (κ ^ 2 * β ^ 2 / 32) := by
  rw [L1.norm_eq_integral_norm, ← fKernel_integral_norm β κ hκ]
  apply integral_congr_ae
  filter_upwards [(fKernel_integrable β κ hκ).coeFn_toL1] with t ht
  exact congrArg norm ht

/-- For positive β the positive gap is more strongly damped. -/
theorem fKernel_positive_gap_lt (β κ ν : ℝ) (hβ : 0 < β) (hκ : 0 < κ) (hν : 0 < ν) :
    (kernelHat (fKernel β κ) ν).re < (kernelHat (fKernel β κ) (-ν)).re := by
  rw [fKernel_fourier β κ hκ, fKernel_fourier β κ hκ, Complex.ofReal_re,
    Complex.ofReal_re, fHat, fHat, Real.exp_lt_exp, neg_sq, mul_neg,
    neg_div 4 (β * ν), sub_neg_eq_add]
  have hp : 0 < β * ν / 4 := by positivity
  exact lt_trans (sub_lt_self _ hp) (lt_add_of_pos_right _ hp)

end StationaryStates.Common
