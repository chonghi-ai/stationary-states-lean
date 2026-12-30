import StationaryStates.Common.ExponentialEnvelope

/-! The positive-index moment and scalar bound for the supremum weight. -/
namespace StationaryStates.Common

theorem expEnvelope_moment (d : ℕ) (C c θ : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hθ : 0 ≤ θ) :
    Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * expEnvelope d C c θ j else 0) := by
  obtain ⟨K, hK, hbound⟩ := expEnvelope_bound d C c θ hC hc
  have hs := (shifted_exp_summable ((d-1)+d) c hc).mul_left K
  refine Summable.of_nonneg_of_le ?_ ?_ hs
  · intro j
    split
    · exact mul_nonneg (by positivity) (expEnvelope_nonneg d C c θ hC hc hθ j)
    · exact le_rfl
  · intro j
    split
    · have hj : (j : ℝ) ≤ 1 + (j : ℝ) := by linarith
      calc
        _ ≤ (1 + (j : ℝ))^(d-1) * (K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hj _) (hbound j)
            (expEnvelope_nonneg d C c θ hC hc hθ j) (by positivity)
        _ = _ := by rw [pow_add]; ring
    · positivity

theorem envelope_far_tail (d N m : ℕ) (hd : 1 ≤ d) (C c θ a : ℝ) (f : (Fin d → ℤ) → ℝ)
    (hC : 0 < C) (hc : 0 < c) (hθ : 0 ≤ θ) (ha : 0 ≤ a) (hf : ∀ y, 0 ≤ f y)
    (hsite : ∀ j : ℕ, m < j → ∀ y ∈ boxShell d N j, f y ≤ expEnvelope d C c θ j * a) :
    Summable (shellTailTerm d N m (expEnvelope d C c θ)) ∧ Summable (outerError d N m f) ∧
    (∑' y, outerError d N m f y) ≤ (∑' j, shellTailTerm d N m (expEnvelope d C c θ) j) * a :=
  far_tail_bound d N m hd a (expEnvelope d C c θ) f ha (expEnvelope_nonneg d C c θ hC hc hθ)
    hf (expEnvelope_moment d C c θ hC hc hθ) hsite

end StationaryStates.Common
