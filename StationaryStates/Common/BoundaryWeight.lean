import StationaryStates.Batch31

/-! The exact scalar factor used by BoundaryUniform and both boundary comparisons. -/
noncomputable section
namespace StationaryStates.Common

def boundaryWeight (d m : ℕ) (M₀ t : ℝ) (k : ℕ) : ℝ :=
  propagationWeight ((4 * (m : ℝ) + 1)^d * M₀) t k

theorem boundaryWeight_eq (d m : ℕ) (M₀ t : ℝ) (k : ℕ) :
    boundaryWeight d m M₀ t k = ((4 * (m : ℝ) + 1)^d * M₀ * t)^k / (k.factorial : ℝ) :=
  rfl

theorem boundaryWeight_mono (d m k : ℕ) (M₀ u t : ℝ)
    (hM : 0 ≤ M₀) (hu : 0 ≤ u) (hut : u ≤ t) :
    0 ≤ boundaryWeight d m M₀ u k ∧ boundaryWeight d m M₀ u k ≤ boundaryWeight d m M₀ t k := by
  have h : 0 ≤ (4 * (m : ℝ) + 1)^d * M₀ := by positivity
  exact ⟨propagationWeight_nonneg h hu k, div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg h hu) (mul_le_mul_of_nonneg_left hut h) k)
    (Nat.cast_nonneg _)⟩

theorem boundary_threshold_iff (d m k : ℕ) (M₀ t : ℝ) (hM : 0 < M₀) :
    Real.exp 2 * (4 * (m : ℝ) + 1)^d * M₀ * t ≤ (k : ℝ) ↔
    t ≤ (k : ℝ) / (Real.exp 2 * M₀ * (4 * (m : ℝ) + 1)^d) := by
  rw [le_div_iff₀ (by positivity)]
  ring_nf

end StationaryStates.Common
