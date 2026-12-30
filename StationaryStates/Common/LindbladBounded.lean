import StationaryStates.Common.LindbladBound

/-! Use the explicit common constant of the manuscripts. After fixing the scalar
data, the comparison threshold is uniform over the interactions and jumps. -/
open Filter
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem lindblad_bounded_comparison (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (β κ s₀ K c : ℝ) (hK : 0 < K) (hc : 0 < c)
    (e : ℕ → ℝ) (hmono : Antitone e) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    let M₀ := samplerBound β κ s₀
    ∀ᶠ N : ℕ in atTop, ∃ hr : r ≤ N,
    ∀ {α : Type} [Fintype α] (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (_hs : SiteSquareBound F s₀),
    let T := lindbladSystem q β κ hκ Φ hΦ F
    SystemLocality T e → ∀ A : LocalObs (latticeBox d r) q,
    ∀ H : ℕ, ∀ hH : 2*N ≤ H, ∀ t ∈ Set.Icc 0 (cutWindow d M₀ N),
    ‖interiorTrajectory T A H (hr.trans (by omega)) t -
      regionEmbed (latticeBox_mono (show N ≤ H by omega)) q (fullTrajectory T A N hr t)‖ ≤
      cutTheta d M₀ e N * ‖A‖ := by
  intro M₀
  filter_upwards [lindblad_volume_comparison d q r hd hq M₀ K c (samplerBound_ge_two β κ s₀)
    hK hc e hmono he hb] with N h
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  intro α inst hκ Φ hΦ F hs
  exact h β κ hκ Φ hΦ F
    (lindbladSystem_bound q hq β κ hκ Φ hΦ F s₀ hs)

theorem lindblad_bounded_pair_comparison (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (β κ s₀ K c : ℝ) (hK : 0 < K) (hc : 0 < c)
    (e : ℕ → ℝ) (hmono : Antitone e) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    let M₀ := samplerBound β κ s₀
    ∀ᶠ N : ℕ in atTop, ∃ hr : r ≤ N,
    ∀ {α : Type} [Fintype α] (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (_hs : SiteSquareBound F s₀),
    let T := lindbladSystem q β κ hκ Φ hΦ F
    SystemLocality T e → ∀ A : LocalObs (latticeBox d r) q,
    ∀ H H' : ℕ, ∀ hH : 2*N ≤ H, ∀ hHH : H ≤ H', ∀ t ∈ Set.Icc 0 (cutWindow d M₀ N),
    ‖regionEmbed (latticeBox_mono hHH) q (interiorTrajectory T A H (hr.trans (by omega)) t) -
      interiorTrajectory T A H' (hr.trans (by omega)) t‖ ≤ 2 * cutTheta d M₀ e N * ‖A‖ := by
  intro M₀
  filter_upwards [lindblad_volume_pair_comparison d q r hd hq M₀ K c (samplerBound_ge_two β κ s₀)
    hK hc e hmono he hb] with N h
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  intro α inst hκ Φ hΦ F hs
  exact h β κ hκ Φ hΦ F
    (lindbladSystem_bound q hq β κ hκ Φ hΦ F s₀ hs)

theorem lindblad_bounded_uniform_cauchy (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (β κ s₀ K c : ℝ) (hK : 0 < K) (hc : 0 < c)
    (e : ℕ → ℝ) (hmono : Antitone e) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j))
    {α : Type} [Fintype α] (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hs : SiteSquareBound F s₀)
    (hl : SystemLocality (lindbladSystem q β κ hκ Φ hΦ F) e)
    (A : LocalObs (latticeBox d r) q) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (ε : ℝ) (hε : 0 < ε) :
    let T := lindbladSystem q β κ hκ Φ hΦ F
    ∃ H₀ : ℕ, ∃ hr : r ≤ H₀, ∀ H H' : ℕ, ∀ hH : H₀ ≤ H, ∀ hHH : H ≤ H',
    ∀ t ∈ Set.Icc 0 t₀,
    ‖regionEmbed (latticeBox_mono hHH) q (interiorTrajectory T A H (hr.trans hH) t) -
      interiorTrajectory T A H' ((hr.trans hH).trans hHH) t‖ < ε := by
  exact lindblad_volume_uniform_cauchy d q r hd hq (samplerBound β κ s₀) K c
    (samplerBound_ge_two β κ s₀) hK hc e hmono he hb β κ hκ Φ hΦ F
    (lindbladSystem_bound q hq β κ hκ Φ hΦ F s₀ hs) hl A t₀ ht₀ ε hε

end StationaryStates.Common
