import StationaryStates.Common.UcpBalanceSize

/-! Uniform error growth in A Lemma 7.3. The constant depends on
the dimension, the local dimension, and the energy scale. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology Asymptotics
variable {d q : ℕ} [NeZero q] {β S : ℝ} {δ : ℕ → ℝ}

theorem entropyAllowance_isBigO (hd : 1 ≤ d) (hβ : 0 ≤ β) (hS : 0 ≤ S)
    (hδ : ∀ j, 0 ≤ δ j) (ht : Tendsto (fun n : ℕ => (n:ℝ)^(d:ℝ) * δ n) atTop (𝓝 0)) :
    entropyAllowance d q β S δ =O[atTop] entropyScaleAt d := by
  let K : ℝ := 16*d*3^(d-1)
  let a := Real.log q + β*S
  let b := Real.log q/2 + β*S
  have hq := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (NeZero.pos q : 1 ≤ q))
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  refine IsBigO.of_bound (2*K*a + 3^d*b + Real.log 2) ?_
  filter_upwards [entropy_shell_size d hd,entropy_delta_size d δ hδ ht,entropy_scale_ge_one d]
    with n hr hu hc
  let W := latticeBox d n \ latticeBox d (balanceInnerRadius d n)
  change ‖2*(W.card:ℝ)*a + δ n * (latticeBox d n).card*b + Real.log 2‖ ≤ _
  have hδ' := hδ n
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (zero_le_one.trans hc)]
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ 2 by norm_num)) ha
  have ht' := mul_le_mul_of_nonneg_right hu hb
  have hg := le_mul_of_one_le_right (show 0 ≤ 3^d*b+Real.log 2 by positivity) hc
  change 2 * (W.card:ℝ) * a ≤ 2 * (K * entropyScaleAt d n) * a at hs
  linarith only [hs,ht',hg]

theorem entropyAllowance_of_bulk {T : FiniteSystem d q}
    (hd : 1 ≤ d) (hβ : 0 ≤ β) (hS : 0 ≤ S) (hu : QuasiBulk T 1 δ) :
    entropyAllowance d q β S δ =O[atTop] (fun n : ℕ => (n:ℝ)^(d-1) * (Real.log n)^(2*d+3)) :=
  entropyAllowance_isBigO hd hβ hS hu.1 (hu.2.1 d)

end StationaryStates.Common
