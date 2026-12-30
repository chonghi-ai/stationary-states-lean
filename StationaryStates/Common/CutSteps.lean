import StationaryStates.Batch33

/-! Integer depth for B lines 1531–1532 and its lower bounds in lines 1594–1595. -/
open Filter
noncomputable section
namespace StationaryStates.Common

theorem cut_depth_lower (N m r : ℕ) (hm : 1 ≤ m) (hN : 2*r + 4*m ≤ N) :
    let k := (N-r)/(2*m)
    1 ≤ k ∧ r + 2*m*k ≤ N ∧ N < r + 2*m*(k+1) ∧
      (N : ℝ) / (4 * (m : ℝ)) ≤ (k : ℝ) := by
  intro k
  obtain ⟨hk, hle, hlt⟩ := cut_depth_bounds N m r hm (by omega)
  refine ⟨hk, hle, hlt, ?_⟩
  change N < r + 2*m*(k+1) at hlt
  rw [Nat.mul_add, Nat.mul_one] at hlt
  have hn : N ≤ k * (4*m) := by
    rw [show k * (4*m) = 2 * (2*m*k) by ring]
    omega
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hn)

def cutSteps (r N : ℕ) : ℕ := (N-r)/(2*logCutoff N)

theorem cut_steps_eventually (r : ℕ) : ∀ᶠ N : ℕ in atTop,
    3 ≤ N ∧ 1 ≤ Real.log (N : ℝ) ∧ 1 ≤ logCutoff N ∧ logCutoff N ≤ N ∧
    2*r + 4*logCutoff N ≤ N ∧ 1 ≤ cutSteps r N ∧
    (N : ℝ) / (4 * (logCutoff N : ℝ)) ≤ (cutSteps r N : ℝ) ∧
    (N : ℝ) / (8 * (Real.log (N : ℝ))^2) ≤ (N : ℝ) / (4 * (logCutoff N : ℝ)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
    (show (0 : ℝ) < 1/16 by norm_num)
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop (4*r),
      hlog.eventually (eventually_ge_atTop 1), logCutoff_bounds,
      tendsto_natCast_atTop_atTop.eventually hsmall] with N hN hr hl hm hs
  have hscale : (Real.log (N : ℝ))^2 ≤ 1/16 * (N : ℝ) := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (N : ℝ))),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using hs
  have hsize : 2*r + 4*logCutoff N ≤ N := by
    have hr' : 4 * (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr
    have h : 2 * (r : ℝ) + 4 * (logCutoff N : ℝ) ≤ (N : ℝ) := by
      linarith only [hr', hscale, hm.2.2.2]
    exact_mod_cast h
  obtain ⟨hk, _, _, hb⟩ := cut_depth_lower N (logCutoff N) r hm.1 hsize
  refine ⟨hN, hl, hm.1, hm.2.1, hsize, hk, hb, ?_⟩
  have hm0 : 0 < (logCutoff N : ℝ) := by exact_mod_cast (show 0 < logCutoff N from hm.1)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (by linarith only [hm.2.2.2])

end StationaryStates.Common
