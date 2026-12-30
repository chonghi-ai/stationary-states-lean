import StationaryStates.Common.GaussTiltBounds

/-! Signed exponential moments on the product of the averaging and jump kernels.
The two tilts have the same sign, giving the exact variance in B L682. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory ProbabilityTheory

def gaussPair (β κ : ℝ) (z : ℝ × ℝ) : ℝ :=
  ‖gaussianKernel z.1‖ * ‖fKernel β κ z.2‖

theorem gaussPair_integrable (β κ : ℝ) (hκ : 0 < κ) :
    Integrable (gaussPair β κ) (volume.prod volume) :=
  gaussianKernel_integrable.norm.mul_prod (fKernel_integrable β κ hκ).norm

theorem gaussPair_mass (β κ : ℝ) :
    (∫ z : ℝ × ℝ, gaussPair β κ z ∂volume.prod volume) = kernelMass (fKernel β κ) := by
  unfold gaussPair
  rw [integral_prod_mul (fun x => ‖gaussianKernel x‖) (fun t => ‖fKernel β κ t‖)]
  change kernelMass gaussianKernel * kernelMass (fKernel β κ) = _
  rw [kernelMass_gaussianKernel, one_mul]

theorem gaussPair_signed_tilt (β κ : ℝ) (hκ : 0 < κ) (b : ℝ) :
    Integrable (fun z : ℝ × ℝ => gaussPair β κ z * Real.exp (b * (z.2 + z.1)))
      (volume.prod volume) ∧
    (∫ z : ℝ × ℝ, gaussPair β κ z * Real.exp (b * (z.2 + z.1)) ∂volume.prod volume) =
      kernelMass (fKernel β κ) * Real.exp ((1 + (κ⁻¹) ^ 2) * b ^ 2 / 2) := by
  let A := kernelMass (fKernel β κ) * Real.exp ((1 + (κ⁻¹) ^ 2) * b ^ 2 / 2)
  have he (z : ℝ × ℝ) : gaussPair β κ z * Real.exp (b * (z.2 + z.1)) =
      A * (gaussianPDFReal b 1 z.1 * (κ * gaussianPDFReal (b / κ) 1 (κ * z.2))) := by
    have hnorm : ‖fKernel β κ z.2‖ =
        kernelMass (fKernel β κ) * κ * ‖gaussianKernel (κ * z.2)‖ := by
      rw [kernelMass, fKernel_integral_norm β κ hκ, fKernel_norm β κ hκ, gaussianKernel,
        Complex.norm_of_nonneg (by positivity), mul_pow, mul_assoc _ (Real.sqrt _)⁻¹]
    have hb : b * z.2 = b / κ * (κ * z.2) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hκ.ne']
    have hv : (1 + (κ⁻¹) ^ 2) * b ^ 2 / 2 = b ^ 2 / 2 + (b / κ) ^ 2 / 2 := by
      rw [div_eq_mul_inv b κ]
      ring
    calc
      _ = kernelMass (fKernel β κ) * κ *
          ((‖gaussianKernel z.1‖ * Real.exp (b * z.1)) *
            (‖gaussianKernel (κ * z.2)‖ * Real.exp (b * z.2))) := by
        rw [gaussPair, hnorm, mul_add, Real.exp_add]
        ring
      _ = _ := by
        rw [hb, gaussian_signed_tilt, gaussian_signed_tilt]
        dsimp only [A]
        rw [hv, Real.exp_add]
        ring
  simp_rw [he]
  have hi := (integrable_gaussianPDFReal b 1).mul_prod
    (((integrable_gaussianPDFReal (b / κ) 1).comp_mul_left' hκ.ne').const_mul κ)
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, integral_prod_mul (gaussianPDFReal b 1)
    (fun t => κ * gaussianPDFReal (b / κ) 1 (κ * t)),
    integral_gaussianPDFReal_eq_one b one_ne_zero, one_mul,
    integral_const_mul, Measure.integral_comp_mul_left (gaussianPDFReal (b / κ) 1) κ,
    integral_gaussianPDFReal_eq_one (b / κ) one_ne_zero, abs_of_pos (inv_pos.mpr hκ),
    smul_eq_mul, mul_one, mul_inv_cancel₀ hκ.ne', mul_one]

theorem gaussPair_tail_le (β κ : ℝ) (hκ : 0 < κ) (R : ℝ) (hR : 0 ≤ R) :
    (∫ z : ℝ × ℝ in {z | R ≤ |z.2 + z.1|}, gaussPair β κ z ∂volume.prod volume) ≤
      kernelMass (fKernel β κ) * (2 * Real.exp (-(R ^ 2) / (2 * (1 + (κ⁻¹) ^ 2)))) := by
  let V := 1 + (κ⁻¹) ^ 2
  have hV : 0 < V := by dsimp only [V]; positivity
  let b := R / V
  have hb : 0 ≤ b := div_nonneg hR hV.le
  obtain ⟨hp, ep⟩ := gaussPair_signed_tilt β κ hκ b
  obtain ⟨hn, en⟩ := gaussPair_signed_tilt β κ hκ (-b)
  have hi := (hp.add hn).mul_const (Real.exp (-b * R))
  have hm : MeasurableSet {z : ℝ × ℝ | R ≤ |z.2 + z.1|} :=
    measurableSet_le measurable_const (measurable_snd.add measurable_fst).abs
  refine (setIntegral_mono_on (gaussPair_integrable β κ hκ).integrableOn
    hi.integrableOn hm ?_).trans ?_
  · intro z hz
    dsimp only [Pi.add_apply]
    have hpos : 0 ≤ gaussPair β κ z := by unfold gaussPair; positivity
    have ht : Real.exp (b * R) ≤
        Real.exp (b * (z.2 + z.1)) + Real.exp (-b * (z.2 + z.1)) := by
      refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show R ≤ |z.2 + z.1| from hz) hb)).trans ?_
      rcases le_total 0 (z.2 + z.1) with h | h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos h, mul_neg, ← neg_mul]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    rw [← mul_add, mul_assoc, neg_mul b R, Real.exp_neg (b * R), ← div_eq_mul_inv]
    exact le_mul_of_one_le_right hpos ((one_le_div (Real.exp_pos _)).mpr ht)
  · refine (setIntegral_le_integral hi (Filter.Eventually.of_forall ?_)).trans_eq ?_
    · intro z
      dsimp only [Pi.add_apply, Pi.zero_apply, gaussPair]
      positivity
    · rw [integral_mul_const, integral_add' hp hn, ep, en, neg_sq, ← two_mul]
      rw [mul_assoc 2, mul_assoc, ← Real.exp_add]
      have he : (1 + (κ⁻¹) ^ 2) * b ^ 2 / 2 + -b * R =
          -(R ^ 2) / (2 * (1 + (κ⁻¹) ^ 2)) := by
        change V * (R / V) ^ 2 / 2 + -(R / V) * R = -(R ^ 2) / (2 * V)
        field_simp
        ring
      rw [he]
      ring

end StationaryStates.Common
