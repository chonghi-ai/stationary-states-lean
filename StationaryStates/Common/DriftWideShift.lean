import StationaryStates.Common.DriftWideLine

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Set Filter
open Complex hiding exp continuous_exp

theorem driftVertical_bound (β : ℝ) (hβ : 0 < β) (t c : ℝ) (hc : |c| ≤ driftWidth β)
    (x : ℝ) :
    ‖kVertical β t c x‖ ≤ Real.exp (-(1/2 : ℝ) * x ^ 2) *
      (Real.exp (c ^ 2 / 2 + |c| * |t|) * Real.sqrt 2) * |c| := by
  unfold kVertical
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
    Real.exp (-(1/2 : ℝ) * x ^ 2) * (Real.exp (c ^ 2 / 2 + |c| * |t|) * Real.sqrt 2)) ?_).trans_eq
      (by rw [sub_zero])
  intro y hy
  have hyc := kContour_strip_segment (uIoc_subset_uIcc hy)
  refine (driftWide_bound β hβ t x y (hyc.trans hc)).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  have hmul : y * t ≤ |c| * |t| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hyc (abs_nonneg _)
  exact add_le_add (div_le_div_of_nonneg_right (sq_le_sq.mpr hyc) (by norm_num)) hmul

theorem driftVertical_vanish (β : ℝ) (hβ : 0 < β) (t c : ℝ) (hc : |c| ≤ driftWidth β)
    (x : ℝ → ℝ) (hx : ∀ T : ℝ, (x T) ^ 2 = T ^ 2) :
    Tendsto (fun T : ℝ => kVertical β t c (x T)) atTop (𝓝 0) := by
  have hg : Tendsto (fun T : ℝ => Real.exp (-(1/2 : ℝ) * T ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)).mpr
        (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
  have h := (hg.mul_const ((Real.exp (c ^ 2 / 2 + |c| * |t|) * Real.sqrt 2))).mul_const |c|
  rw [zero_mul, zero_mul] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun T => norm_nonneg _) ?_
  intro T
  simpa only [hx] using driftVertical_bound β hβ t c hc (x T)

theorem driftWide_rectangle (β : ℝ) (hβ : 0 < β) (t c : ℝ) (hc : |c| ≤ driftWidth β)
    (T : ℝ) :
    ((∫ x : ℝ in -T..T, kContour β t x) -
      (∫ x : ℝ in -T..T, kContour β t (x + c * I))) +
      I * kVertical β t c T - I * kVertical β t c (-T) = 0 := by
  have hd : DifferentiableOn ℂ (kContour β t) (uIcc (-T) T ×ℂ uIcc (0 : ℝ) c) := by
    intro z hz
    exact (driftWide_diff β hβ t z
      ((kContour_strip_segment hz.2).trans hc)).differentiableWithinAt
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (kContour β t)
    (-(T : ℂ)) (T + c * I) (by simpa using hd)
  simpa [kVertical, smul_eq_mul] using hr

theorem driftWide_shift (β : ℝ) (hβ : 0 < β) (t c : ℝ) (hc : |c| ≤ driftWidth β) :
    (∫ x : ℝ, kContour β t x) = ∫ x : ℝ, kContour β t (x + c * I) := by
  have hi : Integrable (fun x : ℝ => kContour β t x) volume := by
    simpa using driftWide_integrable β hβ t 0
      (by rw [abs_zero]; exact (abs_nonneg c).trans hc)
  have h₀ := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have h₁ := intervalIntegral_tendsto_integral (driftWide_integrable β hβ t c hc)
    tendsto_neg_atTop_atBot tendsto_id
  have h₂ := (driftVertical_vanish β hβ t c hc id (fun _ => rfl)).const_mul I
  have h₃ := (driftVertical_vanish β hβ t c hc (fun T => -T) neg_sq).const_mul I
  have hlim := (((h₀.sub h₁).add h₂).sub h₃)
  simp only [id, driftWide_rectangle β hβ t c hc, mul_zero, add_zero, sub_zero] at hlim
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim tendsto_const_nhds)

end StationaryStates.Common
