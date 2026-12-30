import StationaryStates.Common.ScaleGrow

/-! B L1653–1660. A single explicit exponential scale bounds both errors,
uniformly in the eventual lower bound on the box radius. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology

theorem cutScaleChoice_tail (d : ℕ) (M : ℝ) (e : ℕ → ℝ)
    (he : ∀ p : ℝ, Tendsto (fun N : ℕ => (N : ℝ)^p * cutTheta d M e N) atTop (𝓝 0))
    {δ α' : ℝ} (hδ : 0 < δ) (hα' : 0 < α') :
    ∀ᶠ t : ℝ in atTop, cutTheta d M e (cutScaleChoice δ t) ≤ Real.exp (-α' * t) := by
  let p := α' / δ
  have hp : 0 < p := div_pos hα' hδ
  filter_upwards [(cutScaleChoice_tendsto hδ).eventually
    ((he p).eventually (gt_mem_nhds zero_lt_one))] with t ht
  let N := cutScaleChoice δ t
  have hn : Real.exp (δ * t) ≤ (N : ℝ) := Nat.le_ceil _
  have hn0 := (Real.exp_pos _).trans_le hn
  refine (mul_le_mul_iff_right₀ (show 0 < (N : ℝ)^p by positivity)).mp ?_
  refine (show (N : ℝ)^p * cutTheta d M e N < 1 from ht).le.trans ?_
  calc
    (1 : ℝ) = Real.exp (δ * t) ^ p * Real.exp (-α' * t) := by
      rw [← Real.exp_mul, ← Real.exp_add,
        show δ * t * p + -α' * t = 0 by dsimp only [p]; field_simp; ring, Real.exp_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hn hp.le) (Real.exp_pos _).le

theorem cutScaleChoice_decay (d : ℕ) {b α α' δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (ha : δ * ((d : ℝ) * b) ≤ α - α') {t : ℝ} (ht : 0 ≤ t) :
    ((latticeBox d (cutScaleChoice δ t)).card : ℝ) ^ b * Real.exp (-α * t) ≤
      5 ^ ((d : ℝ) * b) * Real.exp (-α' * t) := by
  refine (mul_le_mul_of_nonneg_right (cutScaleChoice_card d hδ ht hb)
    (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ha ht]

theorem cutTheta_rate (d : ℕ) (M : ℝ) (hM : 2 ≤ M) (e : ℕ → ℝ)
    (he : ∀ p : ℝ, Tendsto (fun N : ℕ => (N : ℝ)^p * cutTheta d M e N) atTop (𝓝 0))
    (C b α α' : ℝ) (hC : 0 < C) (hb : 0 < b) (hα' : 0 < α') (ha : α' < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ N₀ : ℕ, ∀ᶠ t : ℝ in atTop, ∃ N : ℕ, N₀ ≤ N ∧
      t ≤ cutWindow d M N ∧ cutTheta d M e N +
        2 * (C * ((latticeBox d N).card : ℝ)^b * Real.exp (-α*t)) ≤ K * Real.exp (-α'*t) := by
  let D := (d : ℝ) * b
  let δ := (α - α') / (D + 1)
  have hD : 0 ≤ D := by unfold D; positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr ha) (by positivity)
  have hc : δ * D ≤ α - α' := by
    have h : δ * (D + 1) = α - α' := div_mul_cancel₀ _ (by positivity)
    linarith only [h, hδ]
  refine ⟨1 + 2 * C * 5 ^ D, by positivity, fun N₀ => ?_⟩
  filter_upwards [(cutScaleChoice_tendsto hδ).eventually (eventually_ge_atTop N₀),
    cutScaleChoice_window d M hM hδ, cutScaleChoice_tail d M e he hδ hα',
    eventually_ge_atTop 0] with t hn hw he' ht
  refine ⟨cutScaleChoice δ t, hn, hw, ?_⟩
  rw [add_mul, one_mul, mul_assoc C, ← mul_assoc 2, mul_assoc (2*C)]
  exact add_le_add he'
    (mul_le_mul_of_nonneg_left (cutScaleChoice_decay d hb hδ hc ht) (by positivity))

end StationaryStates.Common
