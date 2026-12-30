import StationaryStates.Common.KSymbolDeriv

/-! Gaussian moments up to order two suffice for the multiplier and its two derivatives. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory

/-- The logistic factor is continuous and lies between zero and one. -/
theorem kWeight_mul_integrable (β : ℝ) {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (fun x => f x * kWeight β x) volume := by
  have hc : Continuous (kWeight β) := by
    unfold kWeight
    apply Continuous.inv₀ (by fun_prop)
    intro x
    positivity
  refine hf.mul_bdd (c := 1) hc.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro x
  rw [kWeight, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos _).le)

/-- Only degrees zero, one and two occur in the two differentiations. -/
theorem kHat_moments (β : ℝ) :
    Integrable (kHat β) volume ∧ Integrable (fun x => kHat β x * x) volume ∧
      Integrable (fun x => kHat β x * x * x) volume := by
  have hm (n : ℕ) : Integrable (fun x => kHat β x * x ^ n) volume := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by exact lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg n) : -1 < (n : ℝ))
    apply (kWeight_mul_integrable β h).congr
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only [kHat, wHat, kWeight]
    rw [Real.rpow_natCast, show -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2) / 2 by ring, div_eq_mul_inv]
    ring
  exact ⟨by simpa using hm 0, by simpa using hm 1, by simpa [pow_two, mul_assoc] using hm 2⟩

/-- Multiplication by the logarithmic slope costs one moment. -/
theorem kSlope_mul_integrable (β : ℝ) {f : ℝ → ℝ} (hf : Integrable f volume)
    (hx : Integrable (fun x => f x * x) volume) :
    Integrable (fun x => f x * kSlope β x) volume := by
  apply (hx.neg.sub ((hf.sub (kWeight_mul_integrable β hf)).mul_const (β / 2))).congr
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.sub_apply, Pi.neg_apply, kSlope]
  ring

theorem kSymbol_integrable (β : ℝ) : Integrable (kSymbol β) volume :=
  (kHat_moments β).1.ofReal

theorem kFirst_integrable (β : ℝ) : Integrable (kFirst β) volume := by
  obtain ⟨h, hx, _⟩ := kHat_moments β
  apply (kSlope_mul_integrable β h hx).ofReal.congr
  refine Filter.Eventually.of_forall fun x => ?_
  change ((kHat β x * kSlope β x : ℝ) : ℂ) = kFirst β x
  rw [Complex.ofReal_mul]
  rfl

theorem kSecond_integrable (β : ℝ) : Integrable (kSecond β) volume := by
  obtain ⟨h, hx, hxx⟩ := kHat_moments β
  have h₁ := kSlope_mul_integrable β h hx
  have h₁x : Integrable (fun x => kHat β x * kSlope β x * x) volume := by
    simpa only [mul_right_comm (kHat β _) _ _] using kSlope_mul_integrable β hx hxx
  have h₂ := kSlope_mul_integrable β h₁ h₁x
  have hw := kWeight_mul_integrable β h
  have h₃ : Integrable (fun x => kHat β x * (-1 - (β / 2)^2 * kWeight β x * (1 - kWeight β x)))
      volume := by
    apply (h.neg.sub ((hw.sub (kWeight_mul_integrable β hw)).mul_const ((β / 2) ^ 2))).congr
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  apply (h₂.ofReal.add h₃.ofReal).congr
  refine Filter.Eventually.of_forall fun x => ?_
  change ((kHat β x * kSlope β x * kSlope β x : ℝ) : ℂ) +
    ((kHat β x * (-1 - (β / 2)^2 * kWeight β x * (1 - kWeight β x)) : ℝ) : ℂ) = kSecond β x
  simp only [Complex.ofReal_mul, kSecond, kFirst, kSymbol]

end StationaryStates.Common
