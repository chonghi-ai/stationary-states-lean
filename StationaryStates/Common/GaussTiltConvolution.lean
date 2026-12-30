import StationaryStates.Common.GaussTiltPair
import StationaryStates.Common.GaussTiltTails

/-! B L677–686. Integrate the minimum of the trivial and LR bounds, splitting at ℓ/(2v). -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory

def clippedLR (C μ v ℓ t : ℝ) : ℝ :=
  min 2 (C * Real.exp (μ * (v * |t| - ℓ)))

theorem clippedLR_split {ι : Type} [MeasurableSpace ι] {ν : Measure ι}
    (w T : ι → ℝ) (hw : Integrable w ν) (hw₀ : ∀ t, 0 ≤ w t)
    (hT : Measurable T) (C μ v ℓ : ℝ) (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hv : 0 < v) :
    Integrable (fun z => w z * clippedLR C μ v ℓ (T z)) ν ∧
    (∫ z, w z * clippedLR C μ v ℓ (T z) ∂ν) ≤
      (∫ z, w z ∂ν) * (C * Real.exp (-μ * ℓ / 2)) +
        (∫ z in {z | ℓ / (2 * v) ≤ |T z|}, w z ∂ν) * 2 := by
  have hnp (z : ι) : 0 ≤ w z * clippedLR C μ v ℓ (T z) := by
    unfold clippedLR
    exact mul_nonneg (hw₀ _) (le_min (by norm_num) (by positivity))
  have hi : Integrable (fun z => w z * clippedLR C μ v ℓ (T z)) ν := by
    have hm : Measurable (fun z => clippedLR C μ v ℓ (T z)) := by
      unfold clippedLR
      exact measurable_const.min (measurable_const.mul
        (measurable_const.mul ((measurable_const.mul hT.abs).sub measurable_const)).exp)
    refine (hw.mul_const 2).mono' (hw.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (hnp z)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hw₀ z)
  refine ⟨hi, ?_⟩
  let A := {z | ℓ / (2 * v) ≤ |T z|}
  have hA : MeasurableSet A := measurableSet_le measurable_const hT.abs
  have h₁ := hw.mul_const (C * Real.exp (-μ * ℓ / 2))
  have h₂ := (hw.indicator hA).mul_const 2
  refine (integral_mono hi (h₁.add h₂) ?_).trans_eq ?_
  · intro z
    dsimp only [Pi.add_apply]
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (hw₀ z)).trans
        (le_add_of_nonneg_left (mul_nonneg (hw₀ z) (by positivity)))
    rw [Set.indicator_of_notMem hz, zero_mul, add_zero]
    have hf : |T z| * (2 * v) < ℓ := (lt_div_iff₀ (by positivity)).mp (not_le.mp hz)
    refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (hw₀ z)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    linarith [mul_le_mul_of_nonneg_left hf.le hμ]
  · rw [integral_add' h₁ h₂, integral_mul_const, integral_mul_const, integral_indicator hA]

theorem gaussPair_clipped_le (β κ : ℝ) (hκ : 0 < κ)
    (C μ v ℓ : ℝ) (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hv : 0 < v) (hℓ : 0 ≤ ℓ) :
    (∫ s : ℝ, ‖gaussianKernel s‖ *
      (∫ t : ℝ, ‖fKernel β κ (t - s)‖ * clippedLR C μ v ℓ t)) ≤
      kernelMass (fKernel β κ) * (C * Real.exp (-μ * ℓ / 2) +
        4 * Real.exp (-(ℓ ^ 2) / (8 * v ^ 2 * (1 + (κ⁻¹) ^ 2)))) := by
  obtain ⟨hi, hb⟩ := clippedLR_split (gaussPair β κ) (fun z => z.2 + z.1)
    (gaussPair_integrable β κ hκ) (fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (measurable_snd.add measurable_fst) C μ v ℓ hC hμ hv
  rw [gaussPair_mass] at hb
  have hchange (s : ℝ) :
      ‖gaussianKernel s‖ * (∫ t : ℝ, ‖fKernel β κ (t - s)‖ * clippedLR C μ v ℓ t) =
        ∫ t : ℝ, gaussPair β κ (s, t) * clippedLR C μ v ℓ (t + s) := by
    rw [← integral_add_right_eq_self
      (fun t : ℝ => ‖fKernel β κ (t - s)‖ * clippedLR C μ v ℓ t) s, ← integral_const_mul]
    simp only [add_sub_cancel_right, gaussPair, mul_assoc]
  simp_rw [hchange]
  rw [← integral_prod _ hi]
  refine hb.trans ?_
  have htail := gaussPair_tail_le β κ hκ (ℓ / (2 * v)) (by positivity)
  have hv' : -((ℓ / (2 * v)) ^ 2) / (2 * (1 + (κ⁻¹) ^ 2)) =
      -(ℓ ^ 2) / (8 * v ^ 2 * (1 + (κ⁻¹) ^ 2)) := by
    field_simp
    ring
  rw [hv'] at htail
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right htail (show (0:ℝ) ≤ 2 by norm_num))).trans_eq ?_
  ring

theorem fKernel_clipped_le (β κ : ℝ) (hκ : 0 < κ)
    (C μ v ℓ : ℝ) (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hv : 0 < v) (hℓ : 0 ≤ ℓ) :
    (∫ t : ℝ, ‖fKernel β κ t‖ * clippedLR C μ v ℓ t) ≤
      kernelMass (fKernel β κ) * (C * Real.exp (-μ * ℓ / 2) +
        4 * Real.exp (-(ℓ ^ 2) / (8 * v ^ 2 * (1 + (κ⁻¹) ^ 2)))) := by
  have hb := (clippedLR_split (fun t => ‖fKernel β κ t‖) (fun t => t)
    (fKernel_integrable β κ hκ).norm (fun _ => norm_nonneg _)
    measurable_id C μ v ℓ hC hμ hv).2
  refine hb.trans ?_
  have htail := fKernel_tail_le β κ hκ (ℓ / (2 * v)) (by positivity)
  have hv' : -(κ ^ 2 * (ℓ / (2 * v)) ^ 2) / 2 ≤
      -(ℓ ^ 2) / (8 * v ^ 2 * (1 + (κ⁻¹) ^ 2)) := by
    field_simp
    nlinarith [mul_nonneg (sq_nonneg κ) (sq_nonneg ℓ)]
  have ht := htail.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv') (by norm_num))
    (kernelMass_nonneg _))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (show (0:ℝ) ≤ 2 by norm_num))).trans_eq ?_
  rw [← kernelMass]
  ring

end StationaryStates.Common
