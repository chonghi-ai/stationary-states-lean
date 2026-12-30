import StationaryStates.Common.FiniteShellSum
import StationaryStates.Common.ExteriorFlow
import StationaryStates.Common.ComparisonTriangle

/-! B L1530–1580, both comparisons in a single finite ambient algebra.
The first evolution is a sum over S. No infinite-volume flow is used. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem finite_outer_comparison (d q N m r : ℕ) (hd : 1 ≤ d) (_hq : 1 ≤ q)
    (hm : 1 ≤ m) (hN : r + 2*m ≤ N)
    (Y S : Finset (Fin d → ℤ)) (hY : latticeBox d (N+2*m) ⊆ Y)
    (hS : latticeBox d (N+m) ⊆ S) (hSY : S ⊆ Y)
    (G L : (Fin d → ℤ) → LocalObs Y q →ₗ[ℂ] LocalObs Y q)
    (M : ↥(latticeBox d (N-m)) → LocalObs Y q →ₗ[ℂ] LocalObs Y q)
    (Q R : (Fin d → ℤ) → LocalObs Y q →ₗ[ℂ] LocalObs Y q)
    (B : LocalObs (latticeBox d r) q) (t M₀ K c : ℝ)
    (ht : 0 ≤ t) (hM₀ : 2 ≤ M₀) (hK : 0 < K) (hc : 0 < c)
    (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    let I := latticeBox d (N-m)
    let W := latticeBox d N
    let Z := latticeBox d (N+m)
    let hW : W ⊆ Y := Finset.Subset.trans (origin_ball_mono (Nat.le_add_right N m))
      (Finset.Subset.trans hS hSY)
    let A := regionEmbed (boundary_input N r ((Nat.le_add_right r (2*m)).trans hN) hW) q B
    let U := ∑ x, M x
    let V_S := ∑ y ∈ S, G y
    let V_N := ∑ y ∈ W, L y
    let k := (N-r)/(2*m)
    let F := boundaryWeight d m M₀ t k
    let D₂ := shellD2 d N m e
    (∀ x, BoxSupported
      (boundary_inner N m ((Nat.le_mul_of_pos_left m (by decide : 0 < 2)).trans
        ((Nat.le_add_left (2*m) r).trans hN)) hW x) (M x)) →
    (∀ x, M x 1 = 0) →
    (∀ x, ‖(M x).toContinuousLinearMap‖ ≤ M₀) →
    (∀ x : ↥I, ‖(G x.val - M x).toContinuousLinearMap‖ ≤ e m) →
    (∀ x : ↥I, ‖(L x.val - M x).toContinuousLinearMap‖ ≤ e m) →
    (∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v V_S P‖ ≤ ‖P‖) →
    (∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v V_N P‖ ≤ ‖P‖) →
    (∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v U P‖ ≤ ‖P‖) →
    (∀ x, ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport I m) M (ballSupport I m x)) P‖ ≤ ‖P‖) →
    (∀ y, ∀ hy : y ∈ Z \ I, BoxSupported
      (Finset.Subset.trans (boundary_full_subset N m (Finset.mem_sdiff.mp hy).1) hY) (Q y)) →
    (∀ y ∈ Z \ I, Q y 1 = 0) →
    (∀ y ∈ Z \ I, ‖(Q y).toContinuousLinearMap‖ ≤ M₀) →
    (∀ y ∈ Z \ I, ‖(G y - Q y).toContinuousLinearMap‖ ≤ e m) →
    (∀ y ∈ Z \ I, ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport I m) M (latticeBall m y)) P‖ ≤ ‖P‖) →
    (∀ y ∈ W \ I, BoxSupported
      (Finset.Subset.trans (Finset.inter_subset_right (s₁ := latticeBall m y) (s₂ := W)) hW) (R y)) →
    (∀ y ∈ W \ I, R y 1 = 0) →
    (∀ y ∈ W \ I, ‖(R y).toContinuousLinearMap‖ ≤ M₀) →
    (∀ y ∈ W \ I, ‖(L y - R y).toContinuousLinearMap‖ ≤ e m) →
    (∀ y ∈ W \ I, ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport I m) M (latticeBall m y ∩ W)) P‖ ≤ ‖P‖) →
    (∀ j : ℕ, m < j → ∀ y ∈ S ∩ boxShell d N j, ∀ u ∈ Set.Icc 0 t,
      ‖G y (opExp u U A)‖ ≤ e j * ‖A‖) →
    Summable (shellTailTerm d N m e) ∧
    ‖opExp t V_S A - opExp t U A‖ ≤
      t * ‖A‖ * ((Z.card : ℝ) * e m + ((Z \ I).card : ℝ) * M₀ * F + D₂) ∧
    ‖opExp t V_N A - opExp t U A‖ ≤
      t * ‖A‖ * ((W.card : ℝ) * e m + ((W \ I).card : ℝ) * M₀ * F) ∧
    ‖opExp t V_S A - opExp t V_N A‖ ≤
      t * ‖A‖ * (2 * (Z.card : ℝ) * (e m + M₀ * F) + D₂) := by
  intro I W Z hW A U V_S V_N k F D₂
    hT hT1 hM hGM hLM hG hL hU hF hQ hQ1 hQM hGQ hFQ hR hR1 hRM hLR hFR hsite
  have h0 : 0 ≤ M₀ := by linarith only [hM₀]
  have hf0 : 0 ≤ F := (boundaryWeight_mono d m k M₀ t t h0 ht le_rfl).1
  obtain ⟨hk, hsize, _⟩ := cut_depth_bounds N m r hm hN
  have hi : I ⊆ W := origin_ball_mono (Nat.sub_le N m)
  have hwz : W ⊆ Z := origin_ball_mono (Nat.le_add_right N m)
  have hout (u : ℝ) (hu : u ∈ Set.Icc 0 t) :=
    finite_shell_sum d N m hd S ‖A‖ K c (norm_nonneg _) hK hc e he hb
      (fun y => ‖G y (opExp u U A)‖) (fun _ => norm_nonneg _)
      (fun j hj y hy => hsite j hj y hy u hu)
  have hfull : ‖opExp t V_S A - opExp t U A‖ ≤
      t * ‖A‖ * ((Z.card : ℝ) * e m + ((Z \ I).card : ℝ) * M₀ * F + D₂) := by
    refine exterior_flow_bound I Z S (Finset.Subset.trans hi hwz) hS G M A t (e m) M₀ F D₂
      ht (he m) hGM hG hU ?_ (fun u hu => (hout u hu).2)
    intro y hy
    exact boundary_error_uniform N m r k hk hsize y (Finset.mem_sdiff.mp hy).2
      (Finset.Subset.refl (latticeBall m y)) hW M (G y)
      hT hT1 B M₀ t (e m) (he m) h0 hM hU hF (hQ y hy) (hQ1 y hy) (hQM y hy)
      (hGQ y hy) (hFQ y hy)
  have hcut : ‖opExp t V_N A - opExp t U A‖ ≤
      t * ‖A‖ * ((W.card : ℝ) * e m + ((W \ I).card : ℝ) * M₀ * F) := by
    refine cut_flow_bound I W hi L M A t (e m) M₀ F ht (he m) hLM hL hU ?_
    intro y hy
    exact boundary_error_uniform N m r k hk hsize y (Finset.mem_sdiff.mp hy).2
      (Finset.inter_subset_left (s₁ := latticeBall m y) (s₂ := W)) hW M (L y)
      hT hT1 B M₀ t (e m) (he m) h0 hM hU hF (hR y hy) (hR1 y hy) (hRM y hy)
      (hLR y hy) (hFR y hy)
  exact ⟨(hout 0 ⟨le_rfl, ht⟩).1, hfull, hcut,
    comparison_triangle I W Z hwz _ _ _ A t (e m) M₀ F D₂ ht (he m) h0 hf0 hfull hcut⟩

end StationaryStates.Common
