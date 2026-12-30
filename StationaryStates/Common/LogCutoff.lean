import StationaryStates.Batch30

/-! The natural ceiling of the squared natural logarithm in A L888 and B L1594. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

def logCutoff (N : ℕ) : ℕ := ⌈(Real.log (N : ℝ))^2⌉₊

theorem logCutoff_tendsto : Tendsto logCutoff atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop (n := 2) (by decide)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem logCutoff_bounds : ∀ᶠ N : ℕ in atTop,
    1 ≤ logCutoff N ∧ logCutoff N ≤ N ∧
    (Real.log (N : ℝ))^2 ≤ (logCutoff N : ℝ) ∧
    (logCutoff N : ℝ) ≤ 2 * (Real.log (N : ℝ))^2 := by
  have hsq : Tendsto (fun N : ℕ => (Real.log (N : ℝ))^2) atTop atTop :=
    (tendsto_pow_atTop (n := 2) (by decide)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound zero_lt_one
  filter_upwards [hsq.eventually (eventually_ge_atTop 1),
      tendsto_natCast_atTop_atTop.eventually hsmall] with N h1 hn
  change 1 ≤ (Real.log (N : ℝ))^2 at h1
  have h0 := zero_le_one.trans h1
  refine ⟨Nat.ceil_pos.mpr (zero_lt_one.trans_le h1), Nat.ceil_le.mpr ?_, Nat.le_ceil _, ?_⟩
  · simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg h0,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), one_mul] using hn
  · unfold logCutoff
    linarith [Nat.ceil_lt_add_one h0]

end StationaryStates.Common
