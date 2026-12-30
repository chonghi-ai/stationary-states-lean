import StationaryStates.Batch39

/-! B L1583–1602. The scalar budget and its common geometric threshold.
The outer box and time are chosen after the lower bound on N. -/
open Filter
noncomputable section
namespace StationaryStates.Common

theorem cutWindow_tendsto (d : ℕ) (M₀ : ℝ) (hM : 2 ≤ M₀) :
    Tendsto (cutWindow d M₀) atTop atTop := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hM0 : 0 < M₀ := by linarith only [hM]
  have hc : 0 < cutConstant d M₀ := by unfold cutConstant; positivity
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 2*d+2+1)).bound
    (show 0 < 1 / cutConstant d M₀ by positivity)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hlog.eventually (eventually_ge_atTop b),
    hlog.eventually (eventually_ge_atTop 1), tendsto_natCast_atTop_atTop.eventually hsmall]
    with N hb hl hs
  change 1 ≤ Real.log (N : ℝ) at hl
  have hp := zero_lt_one.trans_le hl
  have hscale : (Real.log (N : ℝ))^(2*d+2+1) ≤ 1 / cutConstant d M₀ * N := by
    refine (le_abs_self _).trans ?_
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using hs
  refine hb.trans ((le_div_iff₀ (show 0 < cutConstant d M₀ * (Real.log (N : ℝ))^(2*d+2)
    by positivity)).mpr ?_)
  calc
    _ = cutConstant d M₀ * (Real.log (N : ℝ))^(2*d+2+1) := by rw [pow_succ]; ring
    _ ≤ cutConstant d M₀ * (1 / cutConstant d M₀ * N) := mul_le_mul_of_nonneg_left hscale hc.le
    _ = _ := by rw [← mul_assoc, mul_one_div, div_self hc.ne', one_mul]

theorem bulk_outer_cover (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, 2*N ≤ H →
      latticeBox d (N+2*logCutoff N) ⊆ latticeBox d H ∧
      latticeBox d (N+logCutoff N) ⊆ bulkInterior d H ∧
      bulkInterior d H ⊆ latticeBox d H := by
  obtain ⟨R, hr⟩ := eventually_atTop.1 (cut_steps_eventually 0)
  filter_upwards [eventually_ge_atTop R] with N hN
  intro H hH
  have hn := (hr N hN).2.2.2.2.1
  have hh := (hr H (by omega)).2.2.2.2.1
  unfold bulkInterior
  exact ⟨origin_ball_mono (by omega), origin_ball_mono (by omega),
    origin_ball_mono (Nat.sub_le H (logCutoff H))⟩

theorem outer_window_budget (d r : ℕ) (hd : 1 ≤ d) (M₀ : ℝ) (hM : 2 ≤ M₀)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    ∀ᶠ N : ℕ in atTop,
    let m := logCutoff N
    let Z := latticeBox d (N+m)
    let τ := cutWindow d M₀ N
    1 ≤ m ∧ r+2*m ≤ N ∧ 0 < τ ∧ τ ≤ (N : ℝ) ∧
    (Z.card : ℝ) ≤ (4*(N : ℝ)+1)^d ∧
    Summable (shellTailTerm d N m e) ∧ 0 ≤ shellD2 d N m e ∧
    ∀ t ∈ Set.Icc 0 τ,
    let F := boundaryWeight d m M₀ t (cutSteps r N)
    0 ≤ F ∧ F ≤ cutExp N ∧ ∀ a : ℝ, 0 ≤ a →
      t*a*(2*(Z.card : ℝ)*(e m+M₀*F)+shellD2 d N m e) ≤ cutTheta d M₀ e N * a := by
  have hM0 : 0 ≤ M₀ := by linarith only [hM]
  obtain ⟨_, _, htail⟩ := uniform_tail_bound d hd K c hK hc
  filter_upwards [cut_steps_eventually r, cut_remainder_uniform d r M₀ hM] with N hstep hw
  intro m Z τ
  obtain ⟨_, _, hm, hmn, hsize, _⟩ := hstep
  have hcard : (Z.card : ℝ) ≤ (4*(N : ℝ)+1)^d := by
    rw [show Z = latticeBall (N+m) 0 from rfl, card_latticeBall]
    exact_mod_cast (Nat.pow_le_pow_left (show 2*(N+m)+1 ≤ 4*N+1 by omega) d)
  obtain ⟨hs, hD, _⟩ := htail N m e he hb
  refine ⟨hm, by omega, hw.1, hw.2.1, hcard, hs, hD, ?_⟩
  intro t ht F
  obtain ⟨h0, h1, h2, h3⟩ := hw.2.2 t ht
  have hf : F ≤ cutExp N := h1.trans (h2.trans h3)
  refine ⟨h0, hf, ?_⟩
  intro a ha
  have hloc := he m
  have htN := ht.2.trans hw.2.1
  have ht0 := ht.1
  have hE : 0 ≤ cutExp N := h0.trans hf
  calc
    _ ≤ (N : ℝ)*a*(2*(4*(N : ℝ)+1)^d*(e m+M₀*cutExp N)+shellD2 d N m e) := by gcongr
    _ = _ := by unfold cutTheta; rw [mul_right_comm]

end StationaryStates.Common
