import StationaryStates.Batch24

/-! Strict boundary separation and the propagation depth threshold. -/
namespace StationaryStates.Common

theorem boundary_separation {d : ℕ} (N m r k : ℕ) (hk : 1 ≤ k) (hsize : r + 2*m*k ≤ N)
    {y : Fin d → ℤ} (hy : y ∉ latticeBall (N-m) 0)
    {X : Finset (Fin d → ℤ)} (hX : X ⊆ latticeBall m y) :
    ∀ z ∈ X, ∀ w ∈ latticeBall r (0 : Fin d → ℤ),
      2 * (m : ℝ) * ((k-1 : ℕ) : ℝ) ≤ (N : ℝ) - 2*m - r ∧
      (N : ℝ) - 2*m - r < dist z w := by
  have hm : m ≤ N := by
    have hmk := Nat.mul_le_mul_left (2*m) hk
    omega
  have hout : (N : ℝ) - m < dist y 0 := by
    rw [← Nat.cast_sub hm, ← not_le, ← mem_latticeBall]
    exact hy
  intro z hz w hw
  constructor
  · have hnr : (r : ℝ) + 2*m*k ≤ N := by exact_mod_cast hsize
    rw [Nat.cast_sub hk, Nat.cast_one]
    linarith only [hnr]
  · have hyz : dist y z ≤ (m : ℝ) := by
      rw [dist_comm]
      exact (mem_latticeBall m y z).mp (hX hz)
    have hw0 := (mem_latticeBall r 0 w).mp hw
    linarith only [hout, hyz, hw0, dist_triangle y z 0, dist_triangle z w 0]

end StationaryStates.Common
