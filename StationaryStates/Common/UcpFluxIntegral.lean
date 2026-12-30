import StationaryStates.Common.UcpFluxTrace
import StationaryStates.Common.UcpFluxSchwarz
import StationaryStates.Common.HalfIdentity

/-! Per-site estimates for the integrated gain and the two jump cross terms. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem fluxGaussian_measurable : Measurable gaussianKernel := by
  unfold gaussianKernel
  fun_prop

theorem fluxKernel_measurable (β : ℝ) : Measurable (kKernel β) := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      kSymbol β p.2 * Complex.exp (-(Complex.I * (p.2 : ℂ) * (p.1 : ℂ)))) := by
    unfold kSymbol kHat wHat
    fun_prop
  exact measurable_const.mul (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem fluxTest_gaussian (Y X : Obs ι) (u : ℝ) :
    fluxTest Y (gaussianKernel u • X) = ‖gaussianKernel u‖ * fluxTest Y X := by
  have he : gaussianKernel u = (‖gaussianKernel u‖ : ℂ) := by
    rw [gaussianKernel,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  conv_lhs => rw [he,Complex.coe_smul,map_smul,smul_eq_mul]

variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian) (A : Obs ι)
  (ρ : Density ι)

include hκ hH

theorem fluxTest_gain (Y : Obs ι) (hy : Y.PosSemidef) :
    0 ≤ fluxTest Y (∫ u, gaussianKernel u •
      (boxJump β κ u H A * ρ.mat * (boxJump β κ u H A)ᴴ)) := by
  rw [← (fluxTest Y).integral_comp_comm (obs_l2_integrable
    (boxJump_pre_integrable β κ hκ H hH A ρ.mat))]
  apply integral_nonneg
  intro u
  simp only [Pi.zero_apply,fluxTest_gaussian]
  exact mul_nonneg (norm_nonneg _) (fluxTest_nonneg Y _ hy
    (ρ.positive.mul_mul_conjTranspose_same _))

theorem halfJump_integrable :
    Integrable (fun u => gaussianKernel u • halfJump ρ (boxJump β κ u H A)) volume := by
  let R := CFC.sqrt ρ.mat
  let e := ((LinearMap.mulRight ℝ R).comp (LinearMap.mulLeft ℝ R)).toContinuousLinearMap
  have hu := obs_l2_integrable (boxJump_obs_integrable β κ hκ H hH A 1)
  simp only [Matrix.mul_one] at hu
  have hw := e.integrable_comp hu
  change Integrable (fun u => R * (gaussianKernel u •
    ((boxJump β κ u H A)ᴴ * boxJump β κ u H A)) * R) volume at hw
  simpa only [R,halfJump_eq,smul_sub,Matrix.mul_smul,Matrix.smul_mul] using
    (obs_l2_integrable (boxJump_pre_integrable β κ hκ H hH A ρ.mat)).sub hw

theorem fluxTest_halfIntegral (Y : Obs ι) (hy : Y.PosSemidef)
    {ℓ : ℝ} (hl : ∀ u, ‖boxJump β κ u H A‖ ≤ ℓ)
    (hf : Integrable (fun u => ‖gaussianKernel u‖ *
      hsNorm (halfDifference ρ (boxJump β κ u H A))) volume) :
    -(2 * hsNorm (Y * CFC.sqrt ρ.mat) * ℓ) *
      (∫ u, ‖gaussianKernel u‖ * hsNorm (halfDifference ρ (boxJump β κ u H A))) ≤
      fluxTest Y (∫ u, gaussianKernel u • halfJump ρ (boxJump β κ u H A)) := by
  have hi := halfJump_integrable β κ hκ H hH A ρ
  rw [← integral_const_mul, ← (fluxTest Y).integral_comp_comm hi]
  refine integral_mono (hf.const_mul _) ((fluxTest Y).integrable_comp hi) fun u => ?_
  dsimp only
  rw [fluxTest_gaussian,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (fluxTest_halfJump ρ Y (boxJump β κ u H A) hy (hl u)) (norm_nonneg _)

end StationaryStates.Common
