import StationaryStates.Common.LogStepRatio

/-! The scalar factorial contribution in A lines 931–942. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

theorem bulk_remainder_uniform (d : ℕ) (hd : 1 ≤ d) (M₀ t₀ : ℝ) (hM : 0 ≤ M₀) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Set.Icc (0 : ℝ) t₀,
      0 ≤ boundaryWeight d (logCutoff n) M₀ u (bulkSteps d n) ∧
      boundaryWeight d (logCutoff n) M₀ u (bulkSteps d n) ≤
        boundaryWeight d (logCutoff n) M₀ t₀ (bulkSteps d n) ∧
      boundaryWeight d (logCutoff n) M₀ t₀ (bulkSteps d n) ≤
        Real.exp (-(bulkSteps d n : ℝ)) ∧
      Real.exp (-(bulkSteps d n : ℝ)) ≤ Real.exp (-(Real.log (n : ℝ))^2) := by
  filter_upwards [bulkSteps_bounds d hd, logCutoff_bounds,
      bulk_threshold d hd M₀ t₀] with n hk hm ht
  intro u hu
  obtain ⟨h0, h1, h2⟩ := boundary_weight_exp_bound d (logCutoff n) (bulkSteps d n)
    (hk.1.trans hk.2.1) M₀ u t₀ hM hu.1 hu.2 ht
  have hmk : (logCutoff n : ℝ) ≤ (bulkSteps d n : ℝ) := by exact_mod_cast hk.2.1
  exact ⟨h0, h1, h2, Real.exp_le_exp.mpr (neg_le_neg (hm.2.2.1.trans hmk))⟩

theorem bulk_remainder_poly_decay (d : ℕ) (hd : 1 ≤ d) (M₀ t₀ : ℝ)
    (hM : 0 ≤ M₀) (ht : 1 ≤ t₀) (p : ℝ) (q : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^p * (1 + (n : ℝ))^q *
      boundaryWeight d (logCutoff n) M₀ t₀ (bulkSteps d n)) atTop (𝓝 0) := by
  have he := log_square_poly_decay 1 p q zero_lt_one
  simp only [neg_one_mul] at he
  have h := (bulk_remainder_uniform d hd M₀ t₀ hM).mono fun _ hn =>
    hn t₀ ⟨zero_le_one.trans ht, le_rfl⟩
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [h] with n hn
    exact mul_nonneg (by positivity) hn.1
  · filter_upwards [h] with n hn
    exact mul_le_mul_of_nonneg_left (hn.2.2.1.trans hn.2.2.2) (by positivity)

end StationaryStates.Common
