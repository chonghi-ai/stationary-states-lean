import StationaryStates.Common.UcpBalanceBulk
import StationaryStates.Common.BalanceSizes
import StationaryStates.Common.LogDepth

/-! Counting the sites omitted by the entropy comparison at the exact
logarithmic bulk depth of A Lemmas 7.2 and 7.3. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology
variable (d : ℕ) (hd : 1 ≤ d)

def entropyScaleAt (d n : ℕ) : ℝ := (n : ℝ)^(d-1) * (Real.log n)^(2*d+3)

include hd in
theorem balance_shell_card {n : ℕ} (h : 2 * logCutoff n * bulkSteps d n ≤ n) :
    (latticeBox d n \ latticeBox d (balanceInnerRadius d n)).card ≤
      4*d*logCutoff n*bulkSteps d n*(2*n+1)^(d-1) := by
  let k := logCutoff n * bulkSteps d n
  let r := balanceInnerRadius d n
  have he : r+2*k = n := by
    unfold r k balanceInnerRadius
    rw [← mul_assoc,Nat.sub_add_cancel h]
  have hu := balanceBoundary_le d r k hd
  rw [balanceBoundary,he,show 2*r+4*k+1 = 2*n+1 by omega] at hu
  exact hu.trans_eq (by unfold k;ring)

include hd in
theorem entropy_shell_size :
    ∀ᶠ n : ℕ in atTop,
    ((latticeBox d n \ latticeBox d (balanceInnerRadius d n)).card : ℝ) ≤
      16*d*3^(d-1) * entropyScaleAt d n := by
  filter_upwards [logCutoff_bounds,bulkSteps_bounds d hd,bulk_depth_eventually d hd,
    eventually_ge_atTop 1] with n hm hk hr hn
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_nonneg ha
  have hb : (2*(n:ℝ)+1)^(d-1) ≤ (3*n)^(d-1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hu := Nat.cast_le (α := ℝ) |>.mpr (balance_shell_card d hd hr.1)
  push_cast at hu
  refine hu.trans ((mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hm.2.2.2 (by positivity)) hk.2.2.2
      (by positivity) (by positivity)) hb (by positivity) (by positivity)).trans_eq ?_)
  unfold entropyScaleAt
  rw [mul_pow,show 2*d+3 = 2+(2*d+1) by omega,pow_add]
  ring

theorem entropy_delta_size (δ : ℕ → ℝ) (hδ : ∀ j, 0 ≤ δ j)
    (ht : Tendsto (fun n : ℕ => (n:ℝ)^(d:ℝ) * δ n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, δ n * (latticeBox d n).card ≤ (3:ℝ)^d := by
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with n h hn
  change (n:ℝ)^(d:ℝ) * δ n < 1 at h
  rw [Real.rpow_natCast] at h
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : ((latticeBox d n).card : ℝ) ≤ (3*(n:ℝ))^d := by
    rw [latticeBox,card_latticeBall]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  refine (mul_le_mul_of_nonneg_left hc (hδ n)).trans ?_
  rw [mul_pow, mul_left_comm, mul_comm (δ n)]
  exact mul_le_of_le_one_right (by positivity) h.le

theorem entropy_scale_ge_one : ∀ᶠ n : ℕ in atTop, 1 ≤ entropyScaleAt d n := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1] with n hl hn
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hn)) (one_le_pow₀ hl)

end StationaryStates.Common
