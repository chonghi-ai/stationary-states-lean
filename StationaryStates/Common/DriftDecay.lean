import StationaryStates.Common.DriftWideShift

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory
open Complex hiding exp continuous_exp

theorem kKernel_wide_bound (β : ℝ) (hβ : 0 < β) (t y : ℝ)
    (hy : |y| ≤ driftWidth β) :
    ‖kKernel β t‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (y ^ 2 / 2 + y * t) * Real.sqrt 2) := by
  have he : kKernel β t = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ x : ℝ, kContour β t (x + y * I) := by
    rw [← driftWide_shift β hβ t y hy]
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
    ((Real.exp (y ^ 2 / 2 + y * t) * Real.sqrt 2))
  refine (mul_le_mul_of_nonneg_left
    (integral_mono (driftWide_integrable β hβ t y hy).norm hg
      (fun x => driftWide_bound β hβ t x y hy)) (by positivity)).trans_eq ?_
  rw [integral_mul_const, integral_gaussian, ← mul_assoc, hnorm]

def driftPrefactor (β : ℝ) : ℝ :=
  (Real.sqrt Real.pi)⁻¹ * Real.exp ((driftWidth β)^2/2)

theorem kKernel_wide_decay (β : ℝ) (hβ : 0 < β) (t : ℝ) :
    ‖kKernel β t‖ ≤ driftPrefactor β * Real.exp (-driftWidth β * |t|) := by
  have ha := driftWidth_pos hβ
  obtain ⟨y,hy,he⟩ : ∃ y : ℝ, |y| = driftWidth β ∧ y*t = -driftWidth β * |t| := by
    rcases le_total 0 t with h|h
    · exact ⟨-driftWidth β,by rw [abs_neg,abs_of_pos ha],by rw [abs_of_nonneg h]⟩
    · exact ⟨driftWidth β,abs_of_pos ha,by rw [abs_of_nonpos h,neg_mul_neg]⟩
  refine (kKernel_wide_bound β hβ t y hy.le).trans_eq ?_
  rw [he, show y^2 = driftWidth β ^2 by rw [← hy,sq_abs],
    Real.exp_add, Real.sqrt_mul (by norm_num : (0:ℝ)≤2),driftPrefactor]
  field_simp

end StationaryStates.Common
