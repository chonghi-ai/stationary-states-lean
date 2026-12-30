import StationaryStates.Common.LRThermal

/-! General interactions with the finite (LR′) input at β > 0.
The weight and the comparison threshold are chosen before the finite system. -/
open Filter
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem clock_lr_positive_comparison (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (β κ s₀ : ℝ) (hβ : 0 < β) (hs₀ : 0 ≤ s₀)
    (C μ v : ℝ) (hC : 0 < C) (hμ : 0 < μ) (hv : 0 < v) (θ : ℝ) (hθ : 0 ≤ θ) :
    let M₀ := samplerBound β κ s₀
    let a := lrRate μ v (driftRate β)
    let e := expEnvelope d (lrConstant β κ s₀ C v a) (a/2) θ
    ∀ᶠ N : ℕ in atTop, ∃ hr : r ≤ N,
    ∀ {α : Type} [Fintype α] (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (_hl : FiniteLR Φ C μ v)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (_hs : SiteSquareBound F s₀),
    let T := clockSystem q β κ hκ Φ hΦ F θ
    ∀ A : LocalObs (latticeBox d r) q,
    ∀ H : ℕ, ∀ hH : 2*N ≤ H, ∀ t ∈ Set.Icc 0 (cutWindow d M₀ N),
    ‖interiorTrajectory T A H (hr.trans (by omega)) t -
      regionEmbed (latticeBox_mono (show N ≤ H by omega)) q (fullTrajectory T A N hr t)‖ ≤
      cutTheta d M₀ e N * ‖A‖ := by
  intro M₀ a e
  let P := lrConstant β κ s₀ C v a
  have ha : 0 < a := lrRate_pos hμ hv (driftRate_pos hβ)
  have hc : 0 < a/2 := by positivity
  have hP : 0 < P := lrConstant_pos β κ s₀ C v a hs₀ hC
  obtain ⟨K, hK, hb⟩ := expEnvelope_bound d P (a/2) θ hP hc
  filter_upwards [clock_bounded_comparison d q r hd hq β κ s₀ K (a/2) hK hc e
    (expEnvelope_antitone d P (a/2) θ hP hc) (expEnvelope_nonneg d P (a/2) θ hP hc hθ) hb] with N h
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  intro α inst hκ Φ hΦ hl F hs
  exact h hκ Φ hΦ F θ hθ
    (lr_positive_profiles β κ hβ hκ Φ hΦ F hq s₀ hs C μ v hC hμ hv hl θ hθ).2

theorem clock_lr_positive_pair_comparison (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (β κ s₀ : ℝ) (hβ : 0 < β) (hs₀ : 0 ≤ s₀)
    (C μ v : ℝ) (hC : 0 < C) (hμ : 0 < μ) (hv : 0 < v) (θ : ℝ) (hθ : 0 ≤ θ) :
    let M₀ := samplerBound β κ s₀
    let a := lrRate μ v (driftRate β)
    let e := expEnvelope d (lrConstant β κ s₀ C v a) (a/2) θ
    ∀ᶠ N : ℕ in atTop, ∃ hr : r ≤ N,
    ∀ {α : Type} [Fintype α] (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (_hl : FiniteLR Φ C μ v)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (_hs : SiteSquareBound F s₀),
    let T := clockSystem q β κ hκ Φ hΦ F θ
    ∀ A : LocalObs (latticeBox d r) q,
    ∀ H H' : ℕ, ∀ hH : 2*N ≤ H, ∀ hHH : H ≤ H', ∀ t ∈ Set.Icc 0 (cutWindow d M₀ N),
    ‖regionEmbed (latticeBox_mono hHH) q (interiorTrajectory T A H (hr.trans (by omega)) t) -
      interiorTrajectory T A H' (hr.trans (by omega)) t‖ ≤ 2 * cutTheta d M₀ e N * ‖A‖ := by
  intro M₀ a e
  let P := lrConstant β κ s₀ C v a
  have ha : 0 < a := lrRate_pos hμ hv (driftRate_pos hβ)
  have hc : 0 < a/2 := by positivity
  have hP : 0 < P := lrConstant_pos β κ s₀ C v a hs₀ hC
  obtain ⟨K, hK, hb⟩ := expEnvelope_bound d P (a/2) θ hP hc
  filter_upwards [clock_bounded_pair_comparison d q r hd hq β κ s₀ K (a/2) hK hc e
    (expEnvelope_antitone d P (a/2) θ hP hc) (expEnvelope_nonneg d P (a/2) θ hP hc hθ) hb] with N h
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  intro α inst hκ Φ hΦ hl F hs
  exact h hκ Φ hΦ F θ hθ
    (lr_positive_profiles β κ hβ hκ Φ hΦ F hq s₀ hs C μ v hC hμ hv hl θ hθ).2

theorem clock_lr_positive_uniform_cauchy (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (β κ s₀ : ℝ) (hβ : 0 < β)
    (C μ v : ℝ) (hC : 0 < C) (hμ : 0 < μ) (hv : 0 < v) (θ : ℝ) (hθ : 0 ≤ θ)
    {α : Type} [Fintype α] (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hl : FiniteLR Φ C μ v)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hs : SiteSquareBound F s₀)
    (A : LocalObs (latticeBox d r) q) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (ε : ℝ) (hε : 0 < ε) :
    let T := clockSystem q β κ hκ Φ hΦ F θ
    ∃ H₀ : ℕ, ∃ hr : r ≤ H₀, ∀ H H' : ℕ, ∀ hH : H₀ ≤ H, ∀ hHH : H ≤ H',
    ∀ t ∈ Set.Icc 0 t₀,
    ‖regionEmbed (latticeBox_mono hHH) q (interiorTrajectory T A H (hr.trans hH) t) -
      interiorTrajectory T A H' ((hr.trans hH).trans hHH) t‖ < ε := by
  let a := lrRate μ v (driftRate β)
  let P := lrConstant β κ s₀ C v a
  have ha : 0 < a := lrRate_pos hμ hv (driftRate_pos hβ)
  have hc : 0 < a/2 := by positivity
  have hP : 0 < P := lrConstant_pos β κ s₀ C v a hs.nonneg hC
  obtain ⟨K, hK, hb⟩ := expEnvelope_bound d P (a/2) θ hP hc
  exact clock_bounded_uniform_cauchy d q r hd hq β κ s₀ K (a/2) hK hc (expEnvelope d P (a/2) θ)
    (expEnvelope_antitone d P (a/2) θ hP hc) (expEnvelope_nonneg d P (a/2) θ hP hc hθ) hb
    hκ Φ hΦ F θ hθ
    (lr_positive_profiles β κ hβ hκ Φ hΦ F hq s₀ hs C μ v hC hμ hv hl θ hθ).2 A t₀ ht₀ ε hε

end StationaryStates.Common
