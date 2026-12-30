import StationaryStates.Common.CommutingLocality

/-! Finite-range commuting Clock dynamics. Only model inputs are required. -/
open Filter
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem clock_commuting_comparison (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (β κ s₀ : ℝ) (R : ℕ) :
    let M₀ := samplerBound β κ s₀
    ∀ᶠ N : ℕ in atTop, ∃ hr : r ≤ N,
    ∀ {α : Type} [Fintype α] (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (_hrange : InteractionRange Φ R) (_hcomm : InteractionCommutes Φ)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (θ : ℝ) (_hθ : 0 ≤ θ),
    let T := clockSystem q β κ hκ Φ hΦ F θ
    ∀ A : LocalObs (latticeBox d r) q,
    ∀ H : ℕ, ∀ hH : 2*N ≤ H, ∀ t ∈ Set.Icc 0 (cutWindow d M₀ N),
    ‖interiorTrajectory T A H (hr.trans (by omega)) t -
      regionEmbed (latticeBox_mono (show N ≤ H by omega)) q (fullTrajectory T A N hr t)‖ ≤
      cutTheta d M₀ (cutoffProfile R M₀) N * ‖A‖ := by
  intro M₀
  have hM : 0 < M₀ := lt_of_lt_of_le (by norm_num) (samplerBound_ge_two β κ s₀)
  filter_upwards [clock_bounded_comparison d q r hd hq β κ s₀ (2 * M₀ * Real.exp R) 1
    (by positivity) zero_lt_one (cutoffProfile R M₀) (cutoffProfile_antitone R hM.le)
    (cutoffProfile_nonneg R hM.le) (cutoffProfile_decay d R hM.le)] with N h
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  intro α inst hκ Φ hΦ hrange hcomm F θ hθ
  exact h hκ Φ hΦ F θ hθ
    (clock_commuting_locality β κ hκ Φ hΦ F θ hθ s₀ R hrange hcomm)

theorem clock_commuting_pair_comparison (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (β κ s₀ : ℝ) (R : ℕ) :
    let M₀ := samplerBound β κ s₀
    ∀ᶠ N : ℕ in atTop, ∃ hr : r ≤ N,
    ∀ {α : Type} [Fintype α] (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (_hrange : InteractionRange Φ R) (_hcomm : InteractionCommutes Φ)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (θ : ℝ) (_hθ : 0 ≤ θ),
    let T := clockSystem q β κ hκ Φ hΦ F θ
    ∀ A : LocalObs (latticeBox d r) q,
    ∀ H H' : ℕ, ∀ hH : 2*N ≤ H, ∀ hHH : H ≤ H', ∀ t ∈ Set.Icc 0 (cutWindow d M₀ N),
    ‖regionEmbed (latticeBox_mono hHH) q (interiorTrajectory T A H (hr.trans (by omega)) t) -
      interiorTrajectory T A H' (hr.trans (by omega)) t‖ ≤ 2 * cutTheta d M₀ (cutoffProfile R M₀) N * ‖A‖ := by
  intro M₀
  have hM : 0 < M₀ := lt_of_lt_of_le (by norm_num) (samplerBound_ge_two β κ s₀)
  filter_upwards [clock_bounded_pair_comparison d q r hd hq β κ s₀ (2 * M₀ * Real.exp R) 1
    (by positivity) zero_lt_one (cutoffProfile R M₀) (cutoffProfile_antitone R hM.le)
    (cutoffProfile_nonneg R hM.le) (cutoffProfile_decay d R hM.le)] with N h
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  intro α inst hκ Φ hΦ hrange hcomm F θ hθ
  exact h hκ Φ hΦ F θ hθ
    (clock_commuting_locality β κ hκ Φ hΦ F θ hθ s₀ R hrange hcomm)

theorem clock_commuting_uniform_cauchy (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (β κ s₀ : ℝ) (R : ℕ)
    {α : Type} [Fintype α] (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hrange : InteractionRange Φ R) (hcomm : InteractionCommutes Φ)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (θ : ℝ) (hθ : 0 ≤ θ)
    (A : LocalObs (latticeBox d r) q) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (ε : ℝ) (hε : 0 < ε) :
    let T := clockSystem q β κ hκ Φ hΦ F θ
    ∃ H₀ : ℕ, ∃ hr : r ≤ H₀, ∀ H H' : ℕ, ∀ hH : H₀ ≤ H, ∀ hHH : H ≤ H',
    ∀ t ∈ Set.Icc 0 t₀,
    ‖regionEmbed (latticeBox_mono hHH) q (interiorTrajectory T A H (hr.trans hH) t) -
      interiorTrajectory T A H' ((hr.trans hH).trans hHH) t‖ < ε := by
  let M₀ := samplerBound β κ s₀
  have hM : 0 < M₀ := lt_of_lt_of_le (by norm_num) (samplerBound_ge_two β κ s₀)
  exact clock_bounded_uniform_cauchy d q r hd hq β κ s₀ (2 * M₀ * Real.exp R) 1
    (by positivity) zero_lt_one (cutoffProfile R M₀) (cutoffProfile_antitone R hM.le)
    (cutoffProfile_nonneg R hM.le) (cutoffProfile_decay d R hM.le)
    hκ Φ hΦ F θ hθ (clock_commuting_locality β κ hκ Φ hΦ F θ hθ s₀ R hrange hcomm) A t₀ ht₀ ε hε

end StationaryStates.Common
