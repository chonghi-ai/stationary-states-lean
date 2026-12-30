import StationaryStates.Common.ClockLR
import StationaryStates.Common.FiniteRangeLR

/-! Finite-range Clock dynamics at positive inverse temperature.
Only a diameter and a site strength are required for the interaction estimates. -/
open Filter
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem clock_finiteRange_comparison (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (β κ s₀ : ℝ) (hβ : 0 < β) (hs₀ : 0 ≤ s₀)
    (R : ℕ) (hR : 1 ≤ R) (S : ℝ) (hS : 0 ≤ S) (θ : ℝ) (hθ : 0 ≤ θ) :
    let M₀ := samplerBound β κ s₀
    let C := 2 * Real.exp R
    let v := propagationSpeed d R S
    let a := lrRate 1 v (driftRate β)
    let e := expEnvelope d (lrConstant β κ s₀ C v a) (a/2) θ
    ∀ᶠ N : ℕ in atTop, ∃ hr : r ≤ N,
    ∀ {α : Type} [Fintype α] (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (_hrange : InteractionRange Φ R) (_ht : SiteStrength Φ S)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (_hs : SiteSquareBound F s₀),
    let T := clockSystem q β κ hκ Φ hΦ F θ
    ∀ A : LocalObs (latticeBox d r) q,
    ∀ H : ℕ, ∀ hH : 2*N ≤ H, ∀ t ∈ Set.Icc 0 (cutWindow d M₀ N),
    ‖interiorTrajectory T A H (hr.trans (by omega)) t -
      regionEmbed (latticeBox_mono (show N ≤ H by omega)) q (fullTrajectory T A N hr t)‖ ≤
      cutTheta d M₀ e N * ‖A‖ := by
  intro M₀ C v a e
  have hC : 0 < C := by unfold C; positivity
  have hv : 0 < v := propagationSpeed_pos d R S hS
  filter_upwards [clock_lr_positive_comparison d q r hd hq β κ s₀ hβ hs₀
    C 1 v hC zero_lt_one hv θ hθ] with N h
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  intro α inst hκ Φ hΦ hrange ht F hs
  exact h hκ Φ hΦ (finiteRange_LR Φ hΦ hq R hrange hR S hS ht) F hs

theorem clock_finiteRange_pair_comparison (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (β κ s₀ : ℝ) (hβ : 0 < β) (hs₀ : 0 ≤ s₀)
    (R : ℕ) (hR : 1 ≤ R) (S : ℝ) (hS : 0 ≤ S) (θ : ℝ) (hθ : 0 ≤ θ) :
    let M₀ := samplerBound β κ s₀
    let C := 2 * Real.exp R
    let v := propagationSpeed d R S
    let a := lrRate 1 v (driftRate β)
    let e := expEnvelope d (lrConstant β κ s₀ C v a) (a/2) θ
    ∀ᶠ N : ℕ in atTop, ∃ hr : r ≤ N,
    ∀ {α : Type} [Fintype α] (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (_hrange : InteractionRange Φ R) (_ht : SiteStrength Φ S)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (_hs : SiteSquareBound F s₀),
    let T := clockSystem q β κ hκ Φ hΦ F θ
    ∀ A : LocalObs (latticeBox d r) q,
    ∀ H H' : ℕ, ∀ hH : 2*N ≤ H, ∀ hHH : H ≤ H', ∀ t ∈ Set.Icc 0 (cutWindow d M₀ N),
    ‖regionEmbed (latticeBox_mono hHH) q (interiorTrajectory T A H (hr.trans (by omega)) t) -
      interiorTrajectory T A H' (hr.trans (by omega)) t‖ ≤ 2 * cutTheta d M₀ e N * ‖A‖ := by
  intro M₀ C v a e
  have hC : 0 < C := by unfold C; positivity
  have hv : 0 < v := propagationSpeed_pos d R S hS
  filter_upwards [clock_lr_positive_pair_comparison d q r hd hq β κ s₀ hβ hs₀
    C 1 v hC zero_lt_one hv θ hθ] with N h
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  intro α inst hκ Φ hΦ hrange ht F hs
  exact h hκ Φ hΦ (finiteRange_LR Φ hΦ hq R hrange hR S hS ht) F hs

theorem clock_finiteRange_uniform_cauchy (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (β κ s₀ : ℝ) (hβ : 0 < β)
    (R : ℕ) (hR : 1 ≤ R) (S : ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    {α : Type} [Fintype α] (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hrange : InteractionRange Φ R) (ht : SiteStrength Φ S)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hs : SiteSquareBound F s₀)
    (A : LocalObs (latticeBox d r) q) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (ε : ℝ) (hε : 0 < ε) :
    let T := clockSystem q β κ hκ Φ hΦ F θ
    ∃ H₀ : ℕ, ∃ hr : r ≤ H₀, ∀ H H' : ℕ, ∀ hH : H₀ ≤ H, ∀ hHH : H ≤ H',
    ∀ t ∈ Set.Icc 0 t₀,
    ‖regionEmbed (latticeBox_mono hHH) q (interiorTrajectory T A H (hr.trans hH) t) -
      interiorTrajectory T A H' ((hr.trans hH).trans hHH) t‖ < ε := by
  have hS : 0 ≤ S := by simpa using ht ∅ 0
  exact clock_lr_positive_uniform_cauchy d q r hd hq β κ s₀ hβ
    (2 * Real.exp R) 1 (propagationSpeed d R S) (by positivity) zero_lt_one
    (propagationSpeed_pos d R S hS) θ hθ hκ Φ hΦ (finiteRange_LR Φ hΦ hq R hrange hR S hS ht)
    F hs A t₀ ht₀ ε hε

end StationaryStates.Common
