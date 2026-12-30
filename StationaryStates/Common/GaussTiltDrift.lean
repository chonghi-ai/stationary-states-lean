import StationaryStates.Common.GaussTilt

/-! A L373–375 supplies a scalar pointwise envelope for k.
It suffices to take an exponential moment strictly inside its decay rate. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory

theorem drift_exp_integrable (s : ℝ) (hs : 0 < s) :
    Integrable (fun t : ℝ => Real.exp (-s * |t|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := 0), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic hs 0).congr_fun ?_ measurableSet_Iic
    intro t ht
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp ht), neg_mul_neg]
  · refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]

theorem drift_exp_integral (s : ℝ) (hs : 0 < s) :
    (∫ t : ℝ, Real.exp (-s * |t|)) = 2 / s := by
  have h₁ : (∫ t : ℝ in Set.Iic 0, Real.exp (-s * |t|)) =
      ∫ t : ℝ in Set.Iic 0, Real.exp (s * t) := by
    refine setIntegral_congr_fun measurableSet_Iic ?_
    intro t ht
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp ht), neg_mul_neg]
  have h₂ : (∫ t : ℝ in Set.Ioi 0, Real.exp (-s * |t|)) =
      ∫ t : ℝ in Set.Ioi 0, Real.exp (-s * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp ht)]
  rw [← integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic (drift_exp_integrable s hs),
    Set.compl_Iic, h₁, h₂, integral_exp_mul_Iic hs, integral_exp_mul_Ioi (neg_neg_of_pos hs)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  ring

theorem kKernel_tilt_envelope (β C a b : ℝ)
    (hk : ∀ t : ℝ, ‖kKernel β t‖ ≤ C * Real.exp (-a * |t|)) (t : ℝ) :
    ‖kKernel β t‖ * Real.exp (b * |t|) ≤ C * Real.exp (-(a - b) * |t|) := by
  refine (mul_le_mul_of_nonneg_right (hk t) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem kKernel_hasTilt (β C a b : ℝ) (hC : 0 ≤ C) (hab : b < a)
    (hk : ∀ t : ℝ, ‖kKernel β t‖ ≤ C * Real.exp (-a * |t|)) :
    HasTilt (kKernel β) b := by
  have hi := (drift_exp_integrable (a - b) (sub_pos.mpr hab)).const_mul |C|
  rw [abs_of_nonneg hC] at hi
  refine hi.mono' ((kKernel_integrable β).norm.aestronglyMeasurable.mul
    (show Continuous (fun t : ℝ => Real.exp (b * |t|)) by fun_prop).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact kKernel_tilt_envelope β C a b hk t

theorem kKernel_tiltedMass_le (β C a b : ℝ) (hC : 0 ≤ C) (hab : b < a)
    (hk : ∀ t : ℝ, ‖kKernel β t‖ ≤ C * Real.exp (-a * |t|)) :
    tiltedMass (kKernel β) b ≤ 2 * C / (a - b) := by
  have hi := (drift_exp_integrable (a - b) (sub_pos.mpr hab)).const_mul C
  refine (integral_mono (kKernel_hasTilt β C a b hC hab hk) hi
    (kKernel_tilt_envelope β C a b hk)).trans_eq ?_
  rw [integral_const_mul, drift_exp_integral _ (sub_pos.mpr hab)]
  ring

end StationaryStates.Common
