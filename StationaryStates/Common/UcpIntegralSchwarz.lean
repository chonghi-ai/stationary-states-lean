import StationaryStates.Batch52

/-! Cauchy–Schwarz for a vector-valued integral with separate scalar costs. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter
variable {α E : Type} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sqrt_memLp_two {g : α → ℝ} (hg : Integrable g μ) (hn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    MemLp (fun x => Real.sqrt (g x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable)).mpr
  exact hg.congr (hn.mono fun x hx => (Real.sq_sqrt hx).symm)

theorem norm_integral_schwarz {f : α → E} {g h : α → ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ)
    (hng : ∀ᵐ x ∂μ, 0 ≤ g x) (hnh : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ Real.sqrt (g x) * Real.sqrt (h x)) :
    ‖∫ x, f x ∂μ‖ ≤ Real.sqrt (∫ x, g x ∂μ) * Real.sqrt (∫ x, h x ∂μ) := by
  have hu := sqrt_memLp_two hg hng
  have hv := sqrt_memLp_two hh hnh
  refine (norm_integral_le_of_norm_le (hu.integrable_mul hv) hbound).trans ?_
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (f := fun x => Real.sqrt (g x)) (g := fun x => Real.sqrt (h x))
    Real.HolderConjugate.two_two (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (by simpa using hu) (by simpa using hv)
  have he (u : α → ℝ) (hn : ∀ᵐ x ∂μ, 0 ≤ u x) :
      (∫ x, Real.sqrt (u x) ^ (2:ℝ) ∂μ) = ∫ x, u x ∂μ :=
    integral_congr_ae (hn.mono fun x hx => by dsimp only; rw [Real.rpow_two,Real.sq_sqrt hx])
  rw [he g hng,he h hnh,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hcs
  exact hcs

theorem sqrt_weight_product (a b q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) :
    a * b = Real.sqrt (a^2 / q) * Real.sqrt (q * b^2) := by
  rw [← Real.sqrt_mul (by positivity),div_mul_eq_mul_div, mul_left_comm _ q,
    mul_div_cancel_left₀ _ hq.ne',← mul_pow,Real.sqrt_sq (mul_nonneg ha hb)]

theorem finite_weight_integrable {q : ℝ → ℝ} {φ : ℝ → ℂ}
    (hφ : Measurable φ) (hq : Integrable q volume) (hp : ∀ u, 0 < q u)
    (hf : Integrable (fun u => ‖φ u‖^2 / q u) volume) : Integrable φ volume := by
  have hn : ∀ᵐ u ∂volume, 0 ≤ ‖φ u‖^2 / q u :=
    Eventually.of_forall fun u => div_nonneg (sq_nonneg _) (hp u).le
  have hu := sqrt_memLp_two hf hn
  have hv := sqrt_memLp_two hq (Eventually.of_forall fun u => (hp u).le)
  refine (hu.integrable_mul hv).mono' hφ.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  simpa only [Pi.mul_apply,mul_one,one_pow] using
    (sqrt_weight_product ‖φ u‖ 1 (q u) (norm_nonneg _) zero_le_one (hp u)).le

end StationaryStates.Common
