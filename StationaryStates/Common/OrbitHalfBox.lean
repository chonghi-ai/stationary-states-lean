import StationaryStates.Common.OrbitDepth
import StationaryStates.Common.ShiftRegion
import StationaryStates.Common.OrbitStepBounds

/-! The centered observation box of radius n lies inside the bulk of the
box of radius 2n, with room to translate any fixed finite support. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

theorem halfBox_card (d n : ℕ) :
    ((latticeBox d (2*n)).card : ℝ) ≤ (2 : ℝ)^d * (latticeBox d n).card := by
  rw [latticeBox,latticeBox,card_latticeBall,card_latticeBall]
  exact_mod_cast (show (2*(2*n)+1)^d ≤ 2^d * (2*n+1)^d from by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d)

theorem halfBox_depth (d R : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ logCutoff (2*n) ∧ 1 ≤ bulkSteps d (2*n) ∧
      n + R + 2 * logCutoff (2*n) * bulkSteps d (2*n) ≤ 2*n := by
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 2 + (2*d + 1))).bound
    (show (0 : ℝ) < 1/32 by norm_num)
  have hstep : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => show n ≤ 2*n by omega) tendsto_id
  filter_upwards [hstep.eventually logCutoff_bounds, hstep.eventually (bulkSteps_bounds d hd),
      hstep.eventually (tendsto_natCast_atTop_atTop.eventually hsmall),
      eventually_ge_atTop (2*R)] with n hm hk hn hr
  have hscale : (Real.log ((2*n : ℕ) : ℝ))^(2 + (2*d + 1)) ≤ 1/32 * ((2*n : ℕ) : ℝ) := by
    refine (le_abs_self _).trans ?_
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2*n))]
      using hn
  have hsize : 4 * (2 * (logCutoff (2*n) : ℝ) * (bulkSteps d (2*n) : ℝ)) ≤ ((2*n : ℕ) : ℝ) := by
    calc
      _ ≤ 4 * (2 * (2 * (Real.log ((2*n : ℕ) : ℝ))^2) *
          (2 * (Real.log ((2*n : ℕ) : ℝ))^(2*d + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left hm.2.2.2 (by norm_num)) hk.2.2.2
          (Nat.cast_nonneg _) (by positivity)) (by norm_num)
      _ = 32 * (Real.log ((2*n : ℕ) : ℝ))^(2 + (2*d + 1)) := by
        rw [pow_add _ 2 (2*d + 1)]; ring
      _ ≤ _ := by linarith only [hscale]
  have h : 4 * (2 * logCutoff (2*n) * bulkSteps d (2*n)) ≤ 2*n := by exact_mod_cast hsize
  exact ⟨hk.1,hk.1.trans hk.2.1,by omega⟩

theorem halfBox_bulk (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, latticeBox d n ⊆ bulkInterior d (2*n) := by
  filter_upwards [halfBox_depth d 0 hd] with n h
  have ht := Nat.mul_le_mul_left (2 * logCutoff (2*n)) h.2.1
  exact latticeBox_mono (by omega)

theorem shiftRegion_box {d n R : ℕ} {x : Fin d → ℤ} (hx : x ∈ latticeBox d n) :
    shiftRegion x (latticeBox d R) ⊆ latticeBox d (n+R) := by
  intro y hy
  rw [shiftRegion_mem, latticeBox, mem_latticeBall, dist_zero_right, ← dist_eq_norm] at hy
  rw [latticeBox,mem_latticeBall] at hx
  rw [latticeBox,mem_latticeBall,Nat.cast_add,add_comm]
  exact (dist_triangle y x 0).trans (add_le_add hy hx)

theorem halfBox_subset {d : ℕ} (Y : Finset (Fin d → ℤ)) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ latticeBox d n, shiftRegion x Y ⊆ latticeBox d (2*n) := by
  filter_upwards [stepCount_ball_cover 0 Y] with n h x hx
  rw [two_mul]
  exact (shiftRegion_mono x h).trans (shiftRegion_box hx)

theorem halfBox_cofinal {d : ℕ} (p : Finset (Fin d → ℤ) → Prop) (hp : ∀ᶠ D in atTop, p D) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ latticeBox d n, p (shiftRegion (-x) (latticeBox d (2*n))) := by
  obtain ⟨Y,hY⟩ := eventually_atTop.1 hp
  filter_upwards [halfBox_subset Y] with n h x hx
  apply hY
  exact (shiftRegion_inv x Y).symm.subset.trans (shiftRegion_mono (-x) (h x hx))

end StationaryStates.Common
