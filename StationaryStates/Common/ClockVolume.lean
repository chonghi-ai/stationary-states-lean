import StationaryStates.Common.ActualContracts

/-! The volume threshold is chosen before the sampler, the input, both boxes and time.
Only the uniform single-site norm and locality estimates remain sampler-specific. -/
open Filter
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem clock_volume_comparison (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (M₀ K c : ℝ) (hM₀ : 2 ≤ M₀) (hK : 0 < K) (hc : 0 < c)
    (e : ℕ → ℝ) (hmono : Antitone e) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    ∀ᶠ N : ℕ in atTop, ∃ hr : r ≤ N,
    ∀ {α : Type} [Fintype α] (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (θ : ℝ) (_hθ : 0 ≤ θ),
    let T := clockSystem q β κ hκ Φ hΦ F θ
    SystemBound T M₀ → SystemLocality T e → ∀ A : LocalObs (latticeBox d r) q,
    ∀ H : ℕ, ∀ hH : 2*N ≤ H, ∀ t ∈ Set.Icc 0 (cutWindow d M₀ N),
    ‖interiorTrajectory T A H (hr.trans (by omega)) t -
      regionEmbed (latticeBox_mono (show N ≤ H by omega)) q (fullTrajectory T A N hr t)‖ ≤
      cutTheta d M₀ e N * ‖A‖ := by
  filter_upwards [volume_comparison d q r hd hq M₀ K c hM₀ hK hc e hmono he hb] with N h
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  intro α inst β κ hκ Φ hΦ F θ hθ T hM hl A H hH
  obtain ⟨hs, h1, hcomp⟩ := clockSystem_structural q β κ hκ Φ hΦ F θ
  exact h T hs h1 hM hcomp hl A H hH
    (clockSystem_contracts q β κ hκ Φ hΦ F θ hθ _ _ _ _ _)

theorem clock_volume_pair_comparison (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (M₀ K c : ℝ) (hM₀ : 2 ≤ M₀) (hK : 0 < K) (hc : 0 < c)
    (e : ℕ → ℝ) (hmono : Antitone e) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    ∀ᶠ N : ℕ in atTop, ∃ hr : r ≤ N,
    ∀ {α : Type} [Fintype α] (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (θ : ℝ) (_hθ : 0 ≤ θ),
    let T := clockSystem q β κ hκ Φ hΦ F θ
    SystemBound T M₀ → SystemLocality T e → ∀ A : LocalObs (latticeBox d r) q,
    ∀ H H' : ℕ, ∀ hH : 2*N ≤ H, ∀ hHH : H ≤ H', ∀ t ∈ Set.Icc 0 (cutWindow d M₀ N),
    ‖regionEmbed (latticeBox_mono hHH) q (interiorTrajectory T A H (hr.trans (by omega)) t) -
      interiorTrajectory T A H' (hr.trans (by omega)) t‖ ≤ 2 * cutTheta d M₀ e N * ‖A‖ := by
  filter_upwards [volume_pair_comparison d q r hd hq M₀ K c hM₀ hK hc e hmono he hb] with N h
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  intro α inst β κ hκ Φ hΦ F θ hθ T hM hl A H H' hH hHH
  obtain ⟨hs, h1, hcomp⟩ := clockSystem_structural q β κ hκ Φ hΦ F θ
  exact h T hs h1 hM hcomp hl A H H' hH hHH
    (clockSystem_contracts q β κ hκ Φ hΦ F θ hθ _ _ _ _ _)
    (clockSystem_contracts q β κ hκ Φ hΦ F θ hθ _ _ _ _ _)

theorem clock_volume_uniform_cauchy (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (M₀ K c : ℝ) (hM₀ : 2 ≤ M₀) (hK : 0 < K) (hc : 0 < c)
    (e : ℕ → ℝ) (hmono : Antitone e) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j))
    {α : Type} [Fintype α] (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (θ : ℝ) (hθ : 0 ≤ θ)
    (hM : SystemBound (clockSystem q β κ hκ Φ hΦ F θ) M₀)
    (hl : SystemLocality (clockSystem q β κ hκ Φ hΦ F θ) e)
    (A : LocalObs (latticeBox d r) q) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (ε : ℝ) (hε : 0 < ε) :
    let T := clockSystem q β κ hκ Φ hΦ F θ
    ∃ H₀ : ℕ, ∃ hr : r ≤ H₀, ∀ H H' : ℕ, ∀ hH : H₀ ≤ H, ∀ hHH : H ≤ H',
    ∀ t ∈ Set.Icc 0 t₀,
    ‖regionEmbed (latticeBox_mono hHH) q (interiorTrajectory T A H (hr.trans hH) t) -
      interiorTrajectory T A H' ((hr.trans hH).trans hHH) t‖ < ε := by
  obtain ⟨hs, h1, hcomp⟩ := clockSystem_structural q β κ hκ Φ hΦ F θ
  exact volume_uniform_cauchy d q r hd hq M₀ K c hM₀ hK hc e hmono he hb
    (clockSystem q β κ hκ Φ hΦ F θ) hs h1 hM hcomp hl
    (Eventually.of_forall fun _ _ _ => clockSystem_contracts q β κ hκ Φ hΦ F θ hθ _ _ _ _ _)
    A t₀ ht₀ ε hε

end StationaryStates.Common
