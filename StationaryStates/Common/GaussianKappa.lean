import StationaryStates.Common.DriftKappa

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
theorem entropyGaussian_ratio (β u : ℝ) :
    ‖gaussianKernel u‖^2 / ((gaussianKernel (|u|+β)).re / 4) =
      (4 * exp (β^2/2)) * (‖gaussianKernel u‖ * exp (β * |u|)) := by
  rw [div_eq_iff (div_pos (gaussianKernel_re_pos _) (by norm_num : (0:ℝ)<4)).ne',
    gaussianKernel,gaussianKernel,Complex.ofReal_re,Complex.norm_of_nonneg (by positivity)]
  have h : exp (-(u^2)/2) = exp (β^2/2) * exp (β * |u|) * exp (-((|u|+β)^2)/2) := by
    rw [← exp_add,← exp_add]
    congr 1
    linear_combination (1/2)*sq_abs u
  rw [h]
  ring

theorem entropyGaussian_bound (hβ : 0 < β) (hs : |s| < 1/2) :
    Integrable (fun u => ‖gaussianKernel u‖^2 / entropyQ β s u) volume ∧
    (∫ u, ‖gaussianKernel u‖^2 / entropyQ β s u) ≤ 8 * exp (β^2) := by
  let D := 4 * exp (β^2/2)
  have hD : 0 < D := by unfold D;positivity
  have h (u : ℝ) : ‖gaussianKernel u‖^2 / entropyQ β s u ≤
      D * (‖gaussianKernel u‖ * exp (β * |u|)) :=
    (div_le_div_of_nonneg_left (sq_nonneg _) (div_pos (gaussianKernel_re_pos _)
      (by norm_num)) (entropyQ_lower hβ hs u)).trans_eq (entropyGaussian_ratio β u)
  have hi : Integrable (fun u => ‖gaussianKernel u‖^2 / entropyQ β s u) volume := by
    refine ((gaussianKernel_hasTilt β).const_mul D).mono'
      ((fluxGaussian_measurable.norm.aemeasurable.pow_const 2).div
      (entropyQ_integrable hβ hs).aemeasurable).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (entropyQ_pos hβ hs u).le)]
    exact h u
  refine ⟨hi,(integral_mono hi ((gaussianKernel_hasTilt β).const_mul D) h).trans ?_⟩
  rw [integral_const_mul, ← tiltedMass]
  refine (mul_le_mul_of_nonneg_left (gaussianKernel_tiltedMass_le β) hD.le).trans_eq ?_
  unfold D
  rw [show exp (β^2) = exp (β^2/2) * exp (β^2/2) by rw [← exp_add,add_halves]]
  ring

theorem lemma42c (β : ℝ) (hβ : 0 < β) :
    FiniteDefectWeight β gaussianKernel ∧
      entropyKappa β gaussianKernel ^ 2 ≤ 8 * exp (β^2) ∧ FiniteDefectWeight β (kKernel β) := by
  have h := finiteDefectWeight_of_uniform hβ fluxGaussian_measurable
    (8 * exp (β^2)) (fun s hs => entropyGaussian_bound hβ hs)
  refine ⟨h, ?_, lemma43 β hβ⟩
  rw [entropyKappa_sq β hβ]
  have he := intervalIntegral.integral_mono_on_of_le_Ioo
    (g := fun _ => 8 * exp (β^2)) (by norm_num : (-(1/2):ℝ) ≤ 1/2)
    h.outer intervalIntegrable_const (fun s hs => (entropyGaussian_bound hβ (abs_lt.mpr hs)).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  unfold entropyCost
  linarith

end StationaryStates.Common
