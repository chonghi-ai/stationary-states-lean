import StationaryStates.Common.BulkCards

/-! The scalar error of A, lines 935–942, with both actual cardinalities. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

def bulkDelta (d : ℕ) (M₀ t₀ : ℝ) (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((bulkInterior d n).card : ℝ) * e (logCutoff n) + shellD2 d n (logCutoff n) e +
    ((bulkBoundary d n).card : ℝ) *
      ((2 * M₀ * t₀ * ((bulkInterior d n).card : ℝ) + 1) * e (logCutoff n) +
        M₀ * boundaryWeight d (logCutoff n) M₀ t₀ (bulkSteps d n))

theorem bulk_delta_decay (d : ℕ) (hd : 1 ≤ d) (M₀ t₀ : ℝ) (hM : 2 ≤ M₀) (ht : 1 ≤ t₀)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) (p : ℝ) :
    (∀ n : ℕ, Summable (shellTailTerm d n (logCutoff n) e) ∧ 0 ≤ bulkDelta d M₀ t₀ e n) ∧
    Tendsto (fun n : ℕ => (n : ℝ)^p * bulkDelta d M₀ t₀ e n) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M₀ := by linarith only [hM]
  have ht0 := zero_le_one.trans ht
  obtain ⟨_, _, htail⟩ := uniform_tail_bound d hd K c hK hc
  have hF (n : ℕ) := (boundaryWeight_mono d (logCutoff n) (bulkSteps d n)
    M₀ t₀ t₀ hM0 ht0 le_rfl).1
  have hall (n : ℕ) : Summable (shellTailTerm d n (logCutoff n) e) ∧
      0 ≤ bulkDelta d M₀ t₀ e n := by
    obtain ⟨hs, ht', _⟩ := htail n (logCutoff n) e he hb
    refine ⟨hs, ?_⟩
    have hf := hF n
    have hl := he (logCutoff n)
    unfold bulkDelta
    positivity
  refine ⟨hall, ?_⟩
  have hw := log_weight_decay d hd K c hK hc e he hb p
  have hi := (hw d).1.const_mul ((2 : ℝ)^d)
  have hb₁ := (hw d).1.const_mul ((4 : ℝ)^d)
  have hb₂ := (hw (d+d)).1.const_mul (4^d * (2 * M₀ * t₀) * 2^d)
  have hD := (hw 0).2
  have hr := (bulk_remainder_poly_decay d hd M₀ t₀ hM0 ht p d).const_mul (4^d * M₀)
  have h := (hi.add hD).add ((hb₂.add hb₁).add hr)
  simp only [mul_zero, add_zero, pow_zero, mul_one] at h
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity) (hall n).2) ?_ h
  filter_upwards [bulk_cards_bound d] with n hcard
  obtain ⟨hi', hb'⟩ := hcard
  have hf := hF n
  have hl := he (logCutoff n)
  calc
    _ ≤ (n : ℝ)^p * (2^d * (1 + (n : ℝ))^d * e (logCutoff n) +
        shellD2 d n (logCutoff n) e +
        4^d * (1 + (n : ℝ))^d *
          ((2 * M₀ * t₀ * (2^d * (1 + (n : ℝ))^d) + 1) * e (logCutoff n) +
            M₀ * boundaryWeight d (logCutoff n) M₀ t₀ (bulkSteps d n))) := by
      unfold bulkDelta
      gcongr
    _ = _ := by rw [pow_add _ d d]; ring

end StationaryStates.Common
