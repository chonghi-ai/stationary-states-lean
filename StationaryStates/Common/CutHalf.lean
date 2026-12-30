import StationaryStates.Batch36

/-! B, finite-volume comparison (ii). The uniform scalar budget uses only the
nonnegative tail and applies also when the observable has norm zero. -/
open Filter
noncomputable section
namespace StationaryStates.Common

theorem cut_half_bound (d r : ℕ) (hd : 1 ≤ d) (M₀ : ℝ) (hM : 2 ≤ M₀)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) (cutWindow d M₀ N),
      ∀ a : ℝ, 0 ≤ a →
        t * a * ((latticeBox d N).card : ℝ) *
          (e (logCutoff N) + M₀ * boundaryWeight d (logCutoff N) M₀ t (cutSteps r N)) ≤
        cutTheta d M₀ e N * a / 2 := by
  have hM0 : 0 ≤ M₀ := by linarith only [hM]
  obtain ⟨_, _, htail⟩ := uniform_tail_bound d hd K c hK hc
  filter_upwards [cut_remainder_uniform d r M₀ hM] with N hwindow
  intro t ht a ha
  have htN := ht.2.trans hwindow.2.1
  obtain ⟨hf0, hft, hfk, hk⟩ := hwindow.2.2 t ht
  have hf : boundaryWeight d (logCutoff N) M₀ t (cutSteps r N) ≤ cutExp N :=
    hft.trans (hfk.trans hk)
  have hcard : ((latticeBox d N).card : ℝ) ≤ (4 * (N : ℝ) + 1)^d := by
    rw [latticeBox, card_latticeBall]
    exact_mod_cast (Nat.pow_le_pow_left (show 2*N+1 ≤ 4*N+1 by omega) d)
  have hloc := he (logCutoff N)
  have hD := (htail N (logCutoff N) e he hb).2.1
  calc
    _ ≤ (N : ℝ) * a * (4 * (N : ℝ) + 1)^d * (e (logCutoff N) + M₀ * cutExp N) := by
      have ht0 := ht.1
      have hE : 0 ≤ cutExp N := hf0.trans hf
      gcongr
    _ ≤ _ := by
      unfold cutTheta
      linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hD) ha]

end StationaryStates.Common
