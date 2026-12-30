import StationaryStates.Common.EntropyLowerExp
import StationaryStates.Common.UcpDefectWeight
import StationaryStates.Common.EntropyGateTotal

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
def driftA (β u : ℝ) : ℝ := (gaussianKernel (|u|+β)).re / 4
def driftB (β u : ℝ) : ℝ := driftTailConstant β * exp (-(2*π/β) * |u|)

theorem driftA_pos (β u : ℝ) : 0 < driftA β u :=
  div_pos (gaussianKernel_re_pos _) (by norm_num)

theorem driftB_pos (hβ : 0 < β) (u : ℝ) : 0 < driftB β u :=
  mul_pos (driftTailConstant_pos hβ) (exp_pos _)


theorem entropyGate_inverse {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (Q : ℝ → ℝ)
    (hm : Measurable Q) (h : ∀ s : ℝ, |s| < 1/2 → A ≤ Q s ∧ B * (1/2-|s|) ≤ Q s) :
    IntegrableOn (fun s => 1/Q s) (Set.Ioo (-(1/2):ℝ) (1/2)) volume ∧
    (∫ s in Set.Ioo (-(1/2):ℝ) (1/2), 1/Q s) ≤ 4/B * log ((A+B)/A) := by
  let μ := volume.restrict (Set.Ioo (-(1/2):ℝ) (1/2))
  have ha : ∀ᵐ s ∂μ, |s| < 1/2 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => abs_lt.mpr hs
  have hle : (fun s => 1/Q s) ≤ᵐ[μ] (fun s => entropyGate A B s + entropyGate A B (-s)) := by
    filter_upwards [ha] with s hs
    exact entropyGate_le hA hB hs (h s hs).1 (h s hs).2
  obtain ⟨hg,he⟩ := entropyGate_sum hA hB
  have hi : Integrable (fun s => 1/Q s) μ := by
    refine Integrable.mono' hg (measurable_const.div hm).aestronglyMeasurable ?_
    filter_upwards [ha,hle] with s hs hle'
    rw [Real.norm_of_nonneg (one_div_nonneg.mpr (hA.le.trans (h s hs).1))]
    exact hle'
  exact ⟨hi, (integral_mono_ae hi hg hle).trans_eq he⟩

theorem drift_inverse_bound (hβ : 0 < β) (u : ℝ) :
    IntegrableOn (fun s => 1 / entropyQ β s u) (Set.Ioo (-(1/2):ℝ) (1/2)) volume ∧
    (∫ s in Set.Ioo (-(1/2):ℝ) (1/2), 1 / entropyQ β s u) ≤
      4 / driftB β u * log ((driftA β u+driftB β u)/driftA β u) := by
  have hm : Measurable (fun s => entropyQ β s u) := by
    have fix (Q : ℝ → ℝ → ℝ) (h : Measurable (fun p : ℝ × ℝ => Q p.1 p.2)) :
        Measurable (fun s => Q s u) := h.comp (show Measurable (fun s : ℝ => (s,u)) by fun_prop)
    exact fix (entropyQ β) (entropyQ_joint_measurable β)
  exact entropyGate_inverse (driftA_pos β u) (driftB_pos hβ u) (fun s => entropyQ β s u) hm
    (fun s hs => ⟨entropyQ_lower hβ hs u,entropyQ_lower_exp hβ hs u⟩)

end StationaryStates.Common
