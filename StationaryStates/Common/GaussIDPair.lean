import StationaryStates.Common.GaussIDWeights

/-! B L1739–1751. Weighted overlap of the two Fourier profiles with the
literature rate. Both integrability and the exact coefficient are proved. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory

def litPair (b ν μ ω : ℝ) : ℝ :=
  litGamma b ω * litHat b (ω - ν) * litHat b (ω - μ)

theorem litPair_square {b : ℝ} (hb : 0 < b) (ν μ ω : ℝ) :
    litPair b ν μ ω = litAlpha b ν μ * (b / Real.sqrt Real.pi) *
      Real.exp (-1 * (b * ω - (b * (ν + μ) / 2 - 1) / 2) ^ 2) := by
  have hnorm : (Real.sqrt (Real.sqrt (2 / Real.pi)) * Real.sqrt (b / 2)) ^ 2 =
      (1 / Real.sqrt 2) * (b / Real.sqrt Real.pi) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sqrt_div (by norm_num)]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  let a := Real.sqrt (Real.sqrt (2 / Real.pi)) * Real.sqrt (b / 2)
  let u := -(b ^ 2) * ((ν + μ) / 2) ^ 2 / 4 - b * ((ν + μ) / 2) / 2 -
    b ^ 2 * (ν - μ) ^ 2 / 8
  calc
    _ = a ^ 2 * (Real.exp (-1/4) * Real.exp u *
        Real.exp (-1 * (b * ω - (b * (ν + μ) / 2 - 1) / 2) ^ 2)) := by
      unfold litPair litGamma litHat
      rw [show ∀ x y z : ℝ, x * (a * y) * (a * z) = a ^ 2 * (x * y * z)
        from fun _ _ _ => by ring]
      simp only [← Real.exp_add]
      congr 2
      dsimp only [u]
      ring
    _ = _ := by
      rw [show a ^ 2 = _ from hnorm]
      change _ = (Real.exp (-1/4) / Real.sqrt 2 * Real.exp u) * _ * _
      ring

theorem litPair_integral {b : ℝ} (hb : 0 < b) (ν μ : ℝ) :
    Integrable (litPair b ν μ) volume ∧ (∫ ω : ℝ, litPair b ν μ ω) = litAlpha b ν μ := by
  let g : ℝ → ℝ := fun x => Real.exp (-1 * x ^ 2)
  let d := (b * (ν + μ) / 2 - 1) / 2
  have hg : Integrable g volume := integrable_exp_neg_mul_sq one_pos
  rw [funext (litPair_square hb ν μ)]
  refine ⟨((hg.comp_sub_right d).comp_mul_left' hb.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => g (x - d)) b,
    integral_sub_right_eq_self g d, abs_of_pos (inv_pos.mpr hb), smul_eq_mul,
    show (∫ x : ℝ, g x) = Real.sqrt Real.pi by simpa [g] using integral_gaussian 1]
  field_simp

theorem litPair_complex_integral {b : ℝ} (hb : 0 < b) (ν μ : ℝ) (z : ℂ) :
    Integrable (fun ω => (litPair b ν μ ω : ℂ) * z) volume ∧
    (∫ ω : ℝ, (litPair b ν μ ω : ℂ) * z) = (litAlpha b ν μ : ℂ) * z := by
  obtain ⟨hi, he⟩ := litPair_integral hb ν μ
  refine ⟨hi.ofReal.mul_const z, ?_⟩
  rw [integral_mul_const, integral_complex_ofReal, he]

end StationaryStates.Common
