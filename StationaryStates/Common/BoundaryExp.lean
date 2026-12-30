import StationaryStates.Common.ExpThreshold
import StationaryStates.Common.BoundaryWeight

/-! All times up to t have the same exponential upper bound. -/
namespace StationaryStates.Common

theorem boundary_weight_exp_bound (d m k : ℕ) (hk : 1 ≤ k) (M₀ u t : ℝ)
    (hM : 0 ≤ M₀) (hu : 0 ≤ u) (hut : u ≤ t)
    (hcut : Real.exp 2 * (4 * (m : ℝ) + 1)^d * M₀ * t ≤ (k : ℝ)) :
    0 ≤ boundaryWeight d m M₀ u k ∧ boundaryWeight d m M₀ u k ≤ boundaryWeight d m M₀ t k ∧
    boundaryWeight d m M₀ t k ≤ Real.exp (-(k : ℝ)) := by
  obtain ⟨h0, h1⟩ := boundaryWeight_mono d m k M₀ u t hM hu hut
  have ht := hu.trans hut
  have hcut' : Real.exp 2 * ((4 * (m : ℝ) + 1)^d * M₀ * t) ≤ (k : ℝ) := by
    simpa only [mul_assoc] using hcut
  exact ⟨h0, h1, (factorial_ratio_exp_bound k hk
    ((4 * (m : ℝ) + 1)^d * M₀ * t) (by positivity) hcut').2⟩

theorem boundary_weight_exp_le (d m k : ℕ) (hk : 1 ≤ k) (M₀ u t L : ℝ)
    (hM : 0 ≤ M₀) (hu : 0 ≤ u) (hut : u ≤ t)
    (hcut : Real.exp 2 * (4 * (m : ℝ) + 1)^d * M₀ * t ≤ (k : ℝ)) (hL : L ≤ (k : ℝ)) :
    ((4 * (m : ℝ) + 1)^d * M₀ * u)^k / (k.factorial : ℝ) ≤ Real.exp (-L) := by
  obtain ⟨_, h1, h2⟩ := boundary_weight_exp_bound d m k hk M₀ u t hM hu hut hcut
  exact (h1.trans h2).trans (Real.exp_le_exp.mpr (neg_le_neg hL))

end StationaryStates.Common
