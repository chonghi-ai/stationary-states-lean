import StationaryStates.Common.VolumeComparison
import StationaryStates.Common.EmbeddedPair
import StationaryStates.Common.WindowTolerance

/-! Conditional compact-time Cauchy bounds, without a choice of ambient completion. -/
open Filter
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem volume_pair_comparison (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (M₀ K c : ℝ) (hM₀ : 2 ≤ M₀) (hK : 0 < K) (hc : 0 < c)
    (e : ℕ → ℝ) (hmono : Antitone e) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    ∀ᶠ N : ℕ in atTop, ∃ hr : r ≤ N,
    ∀ T : FiniteSystem d q, SystemSupport T → SystemKillsOne T → SystemBound T M₀ →
    SystemCompatible T → SystemLocality T e → ∀ A : LocalObs (latticeBox d r) q,
    ∀ H H' : ℕ, ∀ hH : 2*N ≤ H, ∀ hHH : H ≤ H',
    ComparisonContracts T N (logCutoff N) (latticeBox d H) (bulkInterior d H)
      (cutWindow d M₀ N) →
    ComparisonContracts T N (logCutoff N) (latticeBox d H') (bulkInterior d H')
      (cutWindow d M₀ N) →
    ∀ t ∈ Set.Icc 0 (cutWindow d M₀ N),
    ‖regionEmbed (latticeBox_mono hHH) q (interiorTrajectory T A H (hr.trans (by omega)) t) -
      interiorTrajectory T A H' (hr.trans (by omega)) t‖ ≤ 2 * cutTheta d M₀ e N * ‖A‖ := by
  filter_upwards [volume_comparison d q r hd hq M₀ K c hM₀ hK hc e hmono he hb] with N h
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  intro T hs h1 hM hcomp hl A H H' hH hHH hflow hflow' t ht
  have ho := h T hs h1 hM hcomp hl A
  exact embedded_pair_bound (latticeBox_mono (show N ≤ H by omega))
    (latticeBox_mono hHH) hq (fullTrajectory T A N hr t) _ _ _ _
    (ho H hH hflow t ht) (ho H' (hH.trans hHH) hflow' t ht)

theorem volume_uniform_cauchy (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (M₀ K c : ℝ) (hM₀ : 2 ≤ M₀) (hK : 0 < K) (hc : 0 < c)
    (e : ℕ → ℝ) (hmono : Antitone e) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j))
    (T : FiniteSystem d q) (hs : SystemSupport T) (h1 : SystemKillsOne T)
    (hM : SystemBound T M₀) (hcomp : SystemCompatible T) (hl : SystemLocality T e)
    (hcontract : ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, 2*N ≤ H →
      ComparisonContracts T N (logCutoff N) (latticeBox d H) (bulkInterior d H)
        (cutWindow d M₀ N))
    (A : LocalObs (latticeBox d r) q) (t₀ : ℝ) (_ht₀ : 0 ≤ t₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∃ hr : r ≤ H₀, ∀ H H' : ℕ, ∀ hH : H₀ ≤ H, ∀ hHH : H ≤ H',
    ∀ t ∈ Set.Icc 0 t₀,
    ‖regionEmbed (latticeBox_mono hHH) q (interiorTrajectory T A H (hr.trans hH) t) -
      interiorTrajectory T A H' ((hr.trans hH).trans hHH) t‖ < ε := by
  obtain ⟨N, ⟨hr, hpair⟩, hflow, ht, herr⟩ :=
    ((volume_pair_comparison d q r hd hq M₀ K c hM₀ hK hc e hmono he hb).and
      (hcontract.and (outer_window_tolerance d hd M₀ hM₀ K c hK hc e he hb ‖A‖ t₀ ε hε))).exists
  refine ⟨2*N, by omega, ?_⟩
  intro H H' hH hHH t hu
  exact (hpair T hs h1 hM hcomp hl A H H' hH hHH (hflow H hH)
    (hflow H' (hH.trans hHH)) t ⟨hu.1, hu.2.trans ht⟩).trans_lt herr

end StationaryStates.Common
