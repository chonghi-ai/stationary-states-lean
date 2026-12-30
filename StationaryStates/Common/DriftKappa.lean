import StationaryStates.Common.UcpFluxIntegral
import StationaryStates.Common.DriftBudget

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
theorem drift_inverse_integrable (hβ : 0 < β) (u : ℝ) :
    IntegrableOn (fun s => ‖kKernel β u‖^2 / entropyQ β s u) (Set.Ioo (-(1/2):ℝ) (1/2)) volume := by
  simp_rw [div_eq_mul_one_div (‖kKernel β u‖^2)]
  exact ((drift_inverse_bound hβ u).1.const_mul _)

theorem drift_inverse_norm_bound (hβ : 0 < β) (u : ℝ) :
    (∫ s in Set.Ioo (-(1/2):ℝ) (1/2), ‖‖kKernel β u‖^2 / entropyQ β s u‖) ≤
      driftCostLimit β u := by
  refine le_trans (le_of_eq ?_) (driftCostLimit_bound hβ u)
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (entropyQ_pos hβ (abs_lt.mpr hs) u).le)]
  ring

theorem lemma43 (β : ℝ) (hβ : 0 < β) : FiniteDefectWeight β (kKernel β) := by
  let f := fun p : ℝ × ℝ => ‖kKernel β p.2‖^2 / entropyQ β p.1 p.2
  have hm : Measurable f :=
    (((fluxKernel_measurable β).comp measurable_snd).norm.pow_const 2).div (entropyQ_joint_measurable β)
  refine (integrable_prod_iff' (μ := volume.restrict (Set.Ioo (-(1/2):ℝ) (1/2)))
    (ν := volume) hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (drift_inverse_integrable hβ),?_⟩
  refine (driftCostLimit_integrable hβ).mono'
    (hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun u => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact drift_inverse_norm_bound hβ u

end StationaryStates.Common
