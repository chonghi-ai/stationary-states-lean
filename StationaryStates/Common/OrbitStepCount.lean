import StationaryStates.Common.OrbitStepBounds

/-! Iteration counts and the two error terms of (Mj). The count in the
manuscript is the square of the ball cardinality. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

def stepCount (d n : ℕ) := (2*n+1)^(d+1)

theorem stepCount_decay (d : ℕ) (C D c s : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (1/2 : ℝ)^stepCount d n * Real.exp (C * ((2*n+1 : ℕ) : ℝ)^d) +
      (stepCount d n : ℝ) * (s/2 * decayProfile d D c n)) atTop (𝓝 0) := by
  simpa only [stepCount, add_zero] using
    (stepCount_geometric d (d+1) (by omega) C).add (stepCount_exponential d (d+1) D c s hc)

theorem stepCount_square_decay (d : ℕ) (hd : 1 ≤ d) (C D c s : ℝ) (hc : 0 < c)
    (x : Fin d → ℤ) :
    Tendsto (fun n : ℕ => (1/2 : ℝ)^((latticeBall n x).card^2) *
      Real.exp (C * (latticeBall n x).card) + (((latticeBall n x).card^2 : ℕ) : ℝ) *
        (s/2 * decayProfile d D c n)) atTop (𝓝 0) := by
  simpa only [card_latticeBall, ← pow_mul, Nat.cast_pow, add_zero] using
    (stepCount_geometric d (d*2) (by omega) C).add (stepCount_exponential d (d*2) D c s hc)

end StationaryStates.Common
