import StationaryStates.Common.DriftWidth

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Set
open Complex hiding exp continuous_exp

theorem driftWide_diff (β : ℝ) (hβ : 0 < β) (t : ℝ) (z : ℂ)
    (hz : |z.im| ≤ driftWidth β) : DifferentiableAt ℂ (kContour β t) z := by
  have hn : 1 + Complex.exp (β * z / 2) ≠ 0 :=
    by
      intro he
      have ha := driftWide_denom hβ z hz
      rw [he,norm_zero,mul_zero] at ha
      exact not_le.mpr zero_lt_one ha
  unfold kContour
  fun_prop (disch := assumption)

theorem driftWide_bound (β : ℝ) (hβ : 0 < β) (t x y : ℝ)
    (hy : |y| ≤ driftWidth β) :
    ‖kContour β t (x + y * I)‖ ≤
      Real.exp (-(1/2 : ℝ) * x ^ 2) * (Real.exp (y ^ 2 / 2 + y * t) * Real.sqrt 2) := by
  let z : ℂ := x + y * I
  have hz : z.im = y := by simp [z]
  have hn := driftWide_denom hβ z (by rwa [hz])
  have he : (-(z ^ 2) / 2).re = -(1/2 : ℝ) * x ^ 2 + y ^ 2 / 2 := by
    rw [← ofReal_ofNat 2, div_ofReal_re, neg_re, sq, mul_re, hz]
    simp only [z, add_re, ofReal_re, mul_I_re, ofReal_im]
    ring
  have ht : (-(I * z * (t : ℂ))).re = y * t := by
    rw [neg_re, mul_re, ofReal_re, ofReal_im, I_mul_re, hz]
    ring
  rw [kContour, norm_mul, norm_div]
  rw [Complex.norm_exp, Complex.norm_exp, he, ht, Real.exp_add,Real.exp_add, ← mul_div_right_comm]
  have hd : 0 < ‖1 + Complex.exp (β*z / 2)‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hn) (by positivity)
  rw [div_le_iff₀ hd]
  dsimp only [z] at *
  convert mul_le_mul_of_nonneg_left hn (show 0 ≤ Real.exp (-(1/2 : ℝ) * x ^ 2) * Real.exp (y ^ 2 / 2) * Real.exp (y*t) by positivity) using 1 <;> ring

theorem driftWide_integrable (β : ℝ) (hβ : 0 < β) (t y : ℝ)
    (hy : |y| ≤ driftWidth β) :
    Integrable (fun x : ℝ => kContour β t (x + y * I)) volume := by
  have hcont : Continuous (fun x : ℝ => kContour β t (x + y * I)) := by
    refine continuous_iff_continuousAt.mpr fun x =>
      (driftWide_diff β hβ t (x + y * I) (by simpa using hy)).continuousAt.comp
        (f := fun x : ℝ => (x : ℂ) + y * I) ?_
    fun_prop
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).mul_const
    (Real.exp (y ^ 2 / 2 + y * t) * Real.sqrt 2)).mono' hcont.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => driftWide_bound β hβ t x y hy

end StationaryStates.Common
