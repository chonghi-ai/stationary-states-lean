import StationaryStates.Common.UcpDefectCost
import StationaryStates.Common.EntropyCost

/-! The translated unit-width Gaussians are admissible in the product
measure. The same estimate applies to both signs of the imaginary shift. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory

theorem shiftedGaussian_measurable (δ r : ℝ) :
    Measurable (fun u => fKernel δ 1 (u-r)) := by
  unfold fKernel gaussianKernel
  fun_prop

theorem shiftedGaussian_weight (β δ r : ℝ) (hβ : 0 < β) (hδ : |δ| = β) :
    FiniteDefectWeight β (fun u => fKernel δ 1 (u-r)) ∧
      defectWeightCost β (fun u => fKernel δ 1 (u-r)) ≤ defectConstant β r := by
  have h := finiteDefectWeight_of_uniform hβ (shiftedGaussian_measurable δ r)
    (4 * (defectConstant β r)^2) (fun s hs => entropyQ_cost β δ r s hβ hδ hs)
  exact ⟨h,defectWeightCost_of_uniform h (Real.sqrt_nonneg _)
    (fun s hs => (entropyQ_cost β δ r s hβ hδ hs).2)⟩

theorem entropyKappa_sq (β : ℝ) (hβ : 0 < β) (φ : ℝ → ℂ) :
    (entropyKappa β φ)^2 = ∫ s in (-(1/2):ℝ)..1/2, entropyCost β φ s := by
  apply Real.sq_sqrt
  rw [intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2),
    integral_Ioc_eq_integral_Ioo]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact integral_nonneg fun u =>
    div_nonneg (sq_nonneg _) (entropyQ_pos hβ (abs_lt.mpr hs) u).le

end StationaryStates.Common
