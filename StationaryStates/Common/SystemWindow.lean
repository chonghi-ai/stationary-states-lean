import StationaryStates.Common.SystemComparison
import StationaryStates.Common.OuterWindow

/-! The choice of N precedes all ambient algebras, generators and times. -/
open Filter
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000 in
theorem system_window_comparison (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (M₀ K c : ℝ) (hM₀ : 2 ≤ M₀) (hK : 0 < K) (hc : 0 < c)
    (e : ℕ → ℝ) (hmono : Antitone e) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    ∀ᶠ N : ℕ in atTop,
    let m := logCutoff N
    let τ := cutWindow d M₀ N
    1 ≤ m ∧ ∃ hN : r + 2*m ≤ N,
    ∀ (Y S : Finset (Fin d → ℤ)), latticeBox d (N+2*m) ⊆ Y →
    ∀ hS : latticeBox d (N+m) ⊆ S, ∀ hSY : S ⊆ Y,
    ∀ T : FiniteSystem d q, SystemSupport T → SystemKillsOne T → SystemBound T M₀ →
    SystemCompatible T → SystemLocality T e → ComparisonContracts T N m Y S τ →
    ∀ B : LocalObs (latticeBox d r) q, ∀ t ∈ Set.Icc 0 τ,
    let W := latticeBox d N
    let Z := latticeBox d (N+m)
    let hW : W ⊆ Y := Finset.Subset.trans (origin_ball_mono (Nat.le_add_right N m))
      (Finset.Subset.trans hS hSY)
    let A := regionEmbed (boundary_input N r ((Nat.le_add_right r (2*m)).trans hN) hW) q B
    let V_S := ∑ y ∈ S, T Y Y y
    let V_N := ∑ y ∈ W, T Y W y
    let F := boundaryWeight d m M₀ t (cutSteps r N)
    let D₂ := shellD2 d N m e
    ‖opExp t V_S A - opExp t V_N A‖ ≤
      t * ‖A‖ * (2 * (Z.card : ℝ) * (e m + M₀ * F) + D₂) ∧
    t * ‖A‖ * (2 * (Z.card : ℝ) * (e m + M₀ * F) + D₂) ≤ cutTheta d M₀ e N * ‖A‖ := by
  filter_upwards [outer_window_budget d r hd M₀ hM₀ K c hK hc e he hb] with N hbud
  obtain ⟨hm, hN, _, _, _, _, _, hcost⟩ := hbud
  intro m τ
  refine ⟨hm, hN, ?_⟩
  intro Y S hY hS hSY T hs h1 hM hcomp hl hflow B t ht W Z hW A V_S V_N F D₂
  exact ⟨(system_outer_comparison d q r hd hq M₀ K c hM₀ hK hc e hmono he hb
    N m hm hN Y S hY hS hSY T hs h1 hM hcomp hl B t ht.1
    (comparisonContracts_mono ht.2 hflow)).2.2.2, (hcost t ht).2.2 ‖A‖ (norm_nonneg _)⟩

end StationaryStates.Common
