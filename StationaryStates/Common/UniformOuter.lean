import StationaryStates.Common.UniformTail

/-! The conditional exterior sum retains the same constant as the scalar tail. -/
namespace StationaryStates.Common

/-- Domination by the unscaled supremum weight supplies the moment for Batch 28. -/
theorem decay_moment (d : ℕ) (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (e : ℕ → ℝ)
    (he : ∀ j, 0 ≤ e j) (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (expEnvelope_moment d K c 0 hK hc le_rfl)
  · intro j
    split
    · exact mul_nonneg (by positivity) (he j)
    · exact le_rfl
  · intro j
    split
    · exact mul_le_mul_of_nonneg_left
        ((hb j).trans (expEnvelope_dominates d K c 0 hK hc le_rfl j).1) (by positivity)
    · exact le_rfl

theorem uniform_outer_bound (d : ℕ) (hd : 1 ≤ d) (K c : ℝ) (hK : 0 < K) (hc : 0 < c) :
    ∃ H : ℝ, 0 < H ∧ ∀ (N m : ℕ) (e : ℕ → ℝ), (∀ j, 0 ≤ e j) →
      (∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) →
      Summable (shellTailTerm d N m e) ∧ 0 ≤ shellD2 d N m e ∧
      shellD2 d N m e ≤
        H * (2 * ((N : ℝ) + m) + 3)^(d-1) * (1 + (m : ℝ))^d * Real.exp (-c * m) ∧
      (m ≤ N → shellD2 d N m e ≤
        H * (4 * (N : ℝ) + 3)^(d-1) * (1 + (N : ℝ))^d * Real.exp (-c * m)) ∧
      ∀ (a : ℝ) (f : (Fin d → ℤ) → ℝ), 0 ≤ a → (∀ y, 0 ≤ f y) →
        (∀ j : ℕ, m < j → ∀ y ∈ boxShell d N j, f y ≤ e j * a) →
        Summable (outerError d N m f) ∧
        (∑' y, outerError d N m f y) ≤ shellD2 d N m e * a ∧
        (∑' y, outerError d N m f y) ≤
          H * (2 * ((N : ℝ) + m) + 3)^(d-1) * (1 + (m : ℝ))^d * Real.exp (-c * m) * a ∧
        (m ≤ N → (∑' y, outerError d N m f y) ≤
          H * (4 * (N : ℝ) + 3)^(d-1) * (1 + (N : ℝ))^d * Real.exp (-c * m) * a) := by
  obtain ⟨H, hH, htail⟩ := uniform_tail_bound d hd K c hK hc
  refine ⟨H, hH, ?_⟩
  intro N m e he hb
  obtain ⟨hs, h0, h1, h2⟩ := htail N m e he hb
  refine ⟨hs, h0, h1, h2, ?_⟩
  intro a f ha hf hsite
  obtain ⟨_, hsum, hub⟩ := far_tail_bound d N m hd a e f ha he hf
    (decay_moment d K c hK hc e he hb) hsite
  exact ⟨hsum, hub, hub.trans (mul_le_mul_of_nonneg_right h1 ha),
    fun hm => hub.trans (mul_le_mul_of_nonneg_right (h2 hm) ha)⟩

theorem uniform_envelope_bound (d : ℕ) (hd : 1 ≤ d) (C c θ : ℝ)
    (hC : 0 < C) (hc : 0 < c) (hθ : 0 ≤ θ) :
    ∃ H : ℝ, 0 < H ∧ ∀ N m : ℕ,
      Summable (shellTailTerm d N m (expEnvelope d C c θ)) ∧ 0 ≤ shellD2 d N m (expEnvelope d C c θ) ∧
      shellD2 d N m (expEnvelope d C c θ) ≤
        H * (2 * ((N : ℝ) + m) + 3)^(d-1) * (1 + (m : ℝ))^d * Real.exp (-c * m) ∧
      (m ≤ N → shellD2 d N m (expEnvelope d C c θ) ≤
        H * (4 * (N : ℝ) + 3)^(d-1) * (1 + (N : ℝ))^d * Real.exp (-c * m)) ∧
      ∀ (a : ℝ) (f : (Fin d → ℤ) → ℝ), 0 ≤ a → (∀ y, 0 ≤ f y) →
        (∀ j : ℕ, m < j → ∀ y ∈ boxShell d N j, f y ≤ expEnvelope d C c θ j * a) →
        Summable (outerError d N m f) ∧
        (∑' y, outerError d N m f y) ≤ shellD2 d N m (expEnvelope d C c θ) * a ∧
        (∑' y, outerError d N m f y) ≤
          H * (2 * ((N : ℝ) + m) + 3)^(d-1) * (1 + (m : ℝ))^d * Real.exp (-c * m) * a ∧
        (m ≤ N → (∑' y, outerError d N m f y) ≤
          H * (4 * (N : ℝ) + 3)^(d-1) * (1 + (N : ℝ))^d * Real.exp (-c * m) * a) := by
  obtain ⟨K, hK, hb⟩ := expEnvelope_bound d C c θ hC hc
  obtain ⟨H, hH, htail⟩ := uniform_outer_bound d hd K c hK hc
  exact ⟨H, hH, fun N m =>
    htail N m (expEnvelope d C c θ) (expEnvelope_nonneg d C c θ hC hc hθ) hb⟩

end StationaryStates.Common
