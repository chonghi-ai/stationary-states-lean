import StationaryStates.Common.GaussTiltBounds

/-! Two-sided tail inequalities from the exponential moments, including R = 0. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory

theorem tiltedMass_tail_bound (φ : ℝ → ℂ) (hφ : Integrable φ volume) (b R : ℝ)
    (hb : 0 ≤ b) (hi : HasTilt φ b) :
    (∫ t : ℝ in {s : ℝ | R ≤ |s|}, ‖φ t‖) ≤ tiltedMass φ b * Real.exp (-b * R) := by
  have hint := Integrable.mul_const hi (Real.exp (-b * R))
  have hs : MeasurableSet {s : ℝ | R ≤ |s|} :=
    measurableSet_le measurable_const measurable_id.abs
  refine (setIntegral_mono_on hφ.norm.integrableOn hint.integrableOn hs ?_).trans ?_
  · intro t ht
    change ‖φ t‖ ≤ ‖φ t‖ * Real.exp (b * |t|) * Real.exp (-b * R)
    rw [mul_assoc, ← Real.exp_add]
    apply le_mul_of_one_le_right (norm_nonneg _)
    rw [Real.one_le_exp_iff, neg_mul, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left ht hb)
  · refine (setIntegral_le_integral hint (Filter.Eventually.of_forall ?_)).trans_eq ?_
    · intro t
      change 0 ≤ ‖φ t‖ * Real.exp (b * |t|) * Real.exp (-b * R)
      positivity
    · rw [integral_mul_const, tiltedMass]

theorem gaussianKernel_tail_le (R : ℝ) (hR : 0 ≤ R) :
    (∫ t : ℝ in {s : ℝ | R ≤ |s|}, ‖gaussianKernel t‖) ≤ 2 * Real.exp (-R ^ 2 / 2) := by
  refine (tiltedMass_tail_bound _ gaussianKernel_integrable R R hR
    (gaussianKernel_hasTilt R)).trans ?_
  refine (mul_le_mul_of_nonneg_right (gaussianKernel_tiltedMass_le R)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem fKernel_tail_le (β κ : ℝ) (hκ : 0 < κ) (R : ℝ) (hR : 0 ≤ R) :
    (∫ t : ℝ in {s : ℝ | R ≤ |s|}, ‖fKernel β κ t‖) ≤
      kernelMass (fKernel β κ) * (2 * Real.exp (-(κ ^ 2 * R ^ 2) / 2)) := by
  refine (tiltedMass_tail_bound _ (fKernel_integrable β κ hκ) (κ ^ 2 * R) R
    (by positivity) (fKernel_hasTilt β κ hκ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (fKernel_tiltedMass_le β κ hκ (κ ^ 2 * R))
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, mul_assoc 2, ← Real.exp_add]
  congr 3
  field_simp
  ring

end StationaryStates.Common
