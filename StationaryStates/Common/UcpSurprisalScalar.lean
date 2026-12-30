import StationaryStates.Batch52

/-! Scalar estimates for B Lemma 5.1. A supporting line for log²(x+e)
handles the large ratios. The small ratios cost exactly 4/e² times the inverse. -/
noncomputable section
namespace StationaryStates.Common
open Real

theorem surprisal_slope_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    2 * log (y + exp 1) / (y + exp 1) ≤ 2 * log (x + exp 1) / (x + exp 1) := by
  let a := x + exp 1
  let b := y + exp 1
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ b := add_le_add_left hxy _
  have hb := ha.trans_le hab
  have hl : 1 ≤ log a := (le_log_iff_exp_le ha).mpr (le_add_of_nonneg_left hx)
  have he := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at he
  have hk : 0 ≤ b/a - 1 := sub_nonneg.mpr ((one_le_div ha).mpr hab)
  have h : log b ≤ log a * b/a := by
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_right hl hk]
  apply (div_le_div_iff₀ hb ha).mpr
  linarith [(le_div_iff₀ ha).mp h]

theorem surprisal_tangent (x T : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ T) :
    log (x + exp 1)^2 ≤ log (T + exp 1)^2 +
      (2 * log (T + exp 1) / (T + exp 1)) * (x-T) := by
  let f := fun u => log (u + exp 1)^2
  let g := fun u => 2 * log (u + exp 1) / (u + exp 1)
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivAt f (g u) u := by
    have hi : HasDerivAt (fun v => v + exp 1) 1 u := (hasDerivAt_id u).add_const _
    have hh := (hi.log (by positivity)).pow 2
    convert hh using 1
    dsimp only [g]
    norm_num
    ring
  have hm (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
      ∃ c ∈ Set.Ioo a b, g c * (b-a) = f b - f a := by
    obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope f g hab
      (fun u hu => (hd u (ha.trans hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => hd u (ha.trans hu.1.le))
    exact ⟨c,hc,(eq_div_iff (sub_pos.mpr hab).ne').mp h⟩
  change f x ≤ f T + g T * (x-T)
  rcases lt_trichotomy x T with h|h|h
  · obtain ⟨c,hc,he⟩ := hm x T hx h
    have hl : g T ≤ g c := surprisal_slope_anti (hx.trans hc.1.le) hc.2.le
    linarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h.le)]
  · simp [h]
  · obtain ⟨c,hc,he⟩ := hm T x ht h
    have hl : g c ≤ g T := surprisal_slope_anti ht hc.1.le
    linarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h.le)]

theorem surprisal_small (x : ℝ) (hx : 0 < x) (h : x ≤ 1) :
    log x ^ 2 ≤ 4 / exp 1 ^ 2 / x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hl := log_le_sub_one_of_pos (div_pos (inv_pos.mpr hs) (exp_pos 1))
  rw [log_div (inv_pos.mpr hs).ne' (exp_pos _).ne',log_inv,log_sqrt hx.le,log_exp] at hl
  have hb : -log x ≤ 2 * ((Real.sqrt x)⁻¹ / exp 1) := by linarith
  rw [← neg_sq (log x)]
  refine (pow_le_pow_left₀ (neg_nonneg.mpr (log_nonpos hx.le h)) hb 2).trans_eq ?_
  rw [mul_pow,div_pow,inv_pow,Real.sq_sqrt hx.le]
  ring

theorem surprisal_scalar (x y T : ℝ) (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ T) :
    y * (log x - log y)^2 ≤ y * log (T + exp 1)^2 +
      (2 * log (T + exp 1) / (T + exp 1)) * (x - y*T) +
      (4 / exp 1^2) * (x⁻¹ * y^2) := by
  have hr := div_pos hx hy
  have hb : log (x/y)^2 ≤ log (x/y + exp 1)^2 + 4 / exp 1^2 / (x/y) := by
    rcases le_total (x/y) 1 with h|h
    · exact (surprisal_small _ hr h).trans (le_add_of_nonneg_left (sq_nonneg _))
    · exact (pow_le_pow_left₀ (log_nonneg h)
        (log_le_log hr (le_add_of_nonneg_right (exp_pos _).le)) 2).trans
        (le_add_of_nonneg_right (by positivity))
  rw [← log_div hx.ne' hy.ne']
  refine (mul_le_mul_of_nonneg_left
    (hb.trans (add_le_add_left (surprisal_tangent _ _ hr.le ht) _)) hy.le).trans_eq ?_
  field_simp

end StationaryStates.Common
