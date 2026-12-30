import StationaryStates.Batch42

/-! The frequency integrand for A L373–375, analytic on the closed strip used for the shift. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory Set
open Complex hiding exp continuous_exp

def kContour (β t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(z ^ 2) / 2) / (1 + Complex.exp (β * z / 2)) *
    Complex.exp (-(I * z * t))

theorem kContour_real (β t x : ℝ) :
    kContour β t x = kSymbol β x * Complex.exp (-(I * (x : ℂ) * t)) := by
  simp only [kContour, kSymbol, kHat, wHat, ofReal_div, ofReal_exp, ofReal_add, ofReal_one,
    ofReal_neg, ofReal_mul, ofReal_pow, ofReal_ofNat]

/-- The real part of the logistic denominator is at least one on the entire strip. -/
theorem kContour_denominator (β : ℝ) (hβ : 0 < β) (z : ℂ)
    (hz : |z.im| ≤ Real.pi / β) :
    1 ≤ ‖1 + Complex.exp (β * z / 2)‖ := by
  have hangle : |((β : ℂ) * z / 2).im| ≤ Real.pi / 2 := by
    rw [← ofReal_ofNat 2, div_ofReal_im, im_ofReal_mul, abs_div, abs_mul, abs_of_pos hβ,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (by rw [mul_comm]; exact (le_div_iff₀ hβ).mp hz)
      (by norm_num)
  have hc := Real.cos_nonneg_of_mem_Icc (abs_le.mp hangle)
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [add_re, one_re, exp_re]
  exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hc)

theorem kContour_differentiableAt (β : ℝ) (hβ : 0 < β) (t : ℝ) (z : ℂ)
    (hz : |z.im| ≤ Real.pi / β) : DifferentiableAt ℂ (kContour β t) z := by
  have hn : 1 + Complex.exp (β * z / 2) ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (kContour_denominator β hβ z hz))
  unfold kContour
  fun_prop (disch := assumption)

theorem kContour_line_bound (β : ℝ) (hβ : 0 < β) (t x y : ℝ)
    (hy : |y| ≤ Real.pi / β) :
    ‖kContour β t (x + y * I)‖ ≤
      Real.exp (-(1/2 : ℝ) * x ^ 2) * Real.exp (y ^ 2 / 2 + y * t) := by
  let z : ℂ := x + y * I
  have hz : z.im = y := by simp [z]
  have hn := kContour_denominator β hβ z (by rwa [hz])
  have he : (-(z ^ 2) / 2).re = -(1/2 : ℝ) * x ^ 2 + y ^ 2 / 2 := by
    rw [← ofReal_ofNat 2, div_ofReal_re, neg_re, sq, mul_re, hz]
    simp only [z, add_re, ofReal_re, mul_I_re, ofReal_im]
    ring
  have ht : (-(I * z * (t : ℂ))).re = y * t := by
    rw [neg_re, mul_re, ofReal_re, ofReal_im, I_mul_re, hz]
    ring
  rw [kContour, norm_mul, norm_div]
  refine (mul_le_mul_of_nonneg_right
    (div_le_self (norm_nonneg _) hn) (norm_nonneg _)).trans_eq ?_
  rw [Complex.norm_exp, Complex.norm_exp, he, ht, Real.exp_add, mul_assoc, Real.exp_add]

theorem kContour_line_integrable (β : ℝ) (hβ : 0 < β) (t y : ℝ)
    (hy : |y| ≤ Real.pi / β) :
    Integrable (fun x : ℝ => kContour β t (x + y * I)) volume := by
  have hcont : Continuous (fun x : ℝ => kContour β t (x + y * I)) := by
    refine continuous_iff_continuousAt.mpr fun x =>
      (kContour_differentiableAt β hβ t (x + y * I) (by simpa using hy)).continuousAt.comp
        (f := fun x : ℝ => (x : ℂ) + y * I) ?_
    fun_prop
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).mul_const
    (Real.exp (y ^ 2 / 2 + y * t))).mono' hcont.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => kContour_line_bound β hβ t x y hy

end StationaryStates.Common
