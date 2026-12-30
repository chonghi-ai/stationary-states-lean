import StationaryStates.Batch32

/-! Natural ceiling for the number of steps in A, lines 888–889. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

def bulkSteps (d n : ℕ) : ℕ := ⌈(Real.log (n : ℝ))^(2*d+1)⌉₊

theorem bulkSteps_bounds (d : ℕ) (hd : 1 ≤ d) : ∀ᶠ n : ℕ in atTop,
    1 ≤ logCutoff n ∧ logCutoff n ≤ bulkSteps d n ∧
    (Real.log (n : ℝ))^(2*d+1) ≤ (bulkSteps d n : ℝ) ∧
    (bulkSteps d n : ℝ) ≤ 2 * (Real.log (n : ℝ))^(2*d+1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [logCutoff_bounds, hlog.eventually (eventually_ge_atTop 1)] with n hm hn
  change 1 ≤ Real.log (n : ℝ) at hn
  have hpow : (Real.log (n : ℝ))^2 ≤ (Real.log (n : ℝ))^(2*d+1) :=
    pow_le_pow_right₀ hn (by omega)
  have h1 := (one_le_pow₀ hn).trans hpow
  refine ⟨hm.1, Nat.ceil_mono hpow, Nat.le_ceil _, ?_⟩
  unfold bulkSteps
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans h1)]

end StationaryStates.Common
