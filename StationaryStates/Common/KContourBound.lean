import StationaryStates.Common.KContourShift

/-! The pointwise bound in A L373–375, with the normalization of angularInverse. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory
open Complex hiding exp continuous_exp

theorem kKernel_shift_bound (β : ℝ) (hβ : 0 < β) (t y : ℝ)
    (hy : |y| ≤ Real.pi / β) :
    ‖kKernel β t‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (y ^ 2 / 2 + y * t) := by
  have he : kKernel β t = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ x : ℝ, kContour β t (x + y * I) := by
    rw [← kContour_shift β hβ t y hy]
    simp only [kContour_real, kKernel, angularInverse]
  have hnorm : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / (1/2)) =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [show Real.pi / (1/2) = 2 * Real.pi by ring]
    apply mul_right_cancel₀ (show Real.sqrt (2 * Real.pi) ≠ 0 by positivity)
    rw [mul_assoc, Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (by positivity),
      inv_mul_cancel₀ (by positivity)]
  rw [he, norm_mul, norm_inv, Complex.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)).trans ?_
  have hg := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)).mul_const
    (Real.exp (y ^ 2 / 2 + y * t))
  refine (mul_le_mul_of_nonneg_left
    (integral_mono (kContour_line_integrable β hβ t y hy).norm hg
      (fun x => kContour_line_bound β hβ t x y hy)) (by positivity)).trans_eq ?_
  rw [integral_mul_const, integral_gaussian, ← mul_assoc, hnorm]

theorem kKernel_exponential_bound (β : ℝ) (hβ : 0 < β) (t : ℝ) :
    ‖kKernel β t‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (Real.pi ^ 2 / (2 * β ^ 2)) * Real.exp (-(Real.pi / β) * |t|) := by
  have hp : 0 < Real.pi / β := by positivity
  rw [mul_assoc, ← Real.exp_add]
  rcases le_total 0 t with ht | ht
  · refine (kKernel_shift_bound β hβ t (-(Real.pi / β))
      (by rw [abs_neg, abs_of_pos hp])).trans_eq ?_
    rw [neg_sq, div_pow, abs_of_nonneg ht]
    congr 2
    ring
  · refine (kKernel_shift_bound β hβ t (Real.pi / β)
      (by rw [abs_of_pos hp])).trans_eq ?_
    rw [div_pow, abs_of_nonpos ht]
    congr 2
    ring

end StationaryStates.Common
