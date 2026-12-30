import StationaryStates.Common.CutHalf

/-! B L1566–1580, L1594–1600. Only the two finite-box flows in comparison (ii). -/
open Filter
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

/-- Full interior balls and clipped boundary tests. Size and time-window bounds
are conclusions. All flow assumptions are made on the single closed window. -/
theorem cut_box_comparison (d q r : ℕ) (hd : 1 ≤ d) (_hq : 1 ≤ q)
    (M₀ : ℝ) (hM₀ : 2 ≤ M₀) (K c : ℝ) (hK : 0 < K) (hc : 0 < c)
    (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    ∀ᶠ N : ℕ in atTop,
    let m := logCutoff N
    let k := cutSteps r N
    let τ := cutWindow d M₀ N
    let W := latticeBox d N
    let I := latticeBox d (N-m)
    let J := W \ I
    1 ≤ m ∧ 1 ≤ k ∧ 0 < τ ∧ τ ≤ (N : ℝ) ∧
    ∃ hN : r + 2*m ≤ N,
    ∀ (L : (Fin d → ℤ) → LocalObs W q →ₗ[ℂ] LocalObs W q)
      (M : ↥I → LocalObs W q →ₗ[ℂ] LocalObs W q)
      (Q : (Fin d → ℤ) → LocalObs W q →ₗ[ℂ] LocalObs W q)
      (B : LocalObs (latticeBox d r) q),
    let A := regionEmbed (origin_ball_mono (d := d) ((Nat.le_add_right r (2*m)).trans hN)) q B
    let U := ∑ x, M x
    let V := ∑ x ∈ W, L x
    (∀ x, BoxSupported
      (boundary_inner N m ((Nat.le_mul_of_pos_left m (by decide : 0 < 2)).trans
        ((Nat.le_add_left (2*m) r).trans hN)) (Finset.Subset.refl W) x) (M x)) →
    (∀ x, M x 1 = 0) →
    (∀ x, ‖(M x).toContinuousLinearMap‖ ≤ M₀) →
    (∀ x : ↥I, ‖(L x.val - M x).toContinuousLinearMap‖ ≤ e m) →
    (∀ v ∈ Set.Icc 0 τ, ∀ P, ‖opExp v V P‖ ≤ ‖P‖) →
    (∀ v ∈ Set.Icc 0 τ, ∀ P, ‖opExp v U P‖ ≤ ‖P‖) →
    (∀ x, ∀ v ∈ Set.Icc 0 τ, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport I m) M (ballSupport I m x)) P‖ ≤ ‖P‖) →
    (∀ y ∈ J, BoxSupported
      (Finset.inter_subset_right (s₁ := latticeBall m y) (s₂ := W)) (Q y)) →
    (∀ y ∈ J, Q y 1 = 0) →
    (∀ y ∈ J, ‖(Q y).toContinuousLinearMap‖ ≤ M₀) →
    (∀ y ∈ J, ‖(L y - Q y).toContinuousLinearMap‖ ≤ e m) →
    (∀ y ∈ J, ∀ v ∈ Set.Icc 0 τ, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport I m) M (latticeBall m y ∩ W)) P‖ ≤ ‖P‖) →
    ∀ t ∈ Set.Icc 0 τ,
    let F := boundaryWeight d m M₀ t k
    ‖opExp t V A - opExp t U A‖ ≤ t * ‖A‖ * (W.card : ℝ) * (e m + M₀ * F) ∧
      t * ‖A‖ * (W.card : ℝ) * (e m + M₀ * F) ≤ cutTheta d M₀ e N * ‖A‖ / 2 := by
  have h0 : 0 ≤ M₀ := by linarith only [hM₀]
  filter_upwards [cut_steps_eventually r, cut_remainder_uniform d r M₀ hM₀,
    cut_half_bound d r hd M₀ hM₀ K c hK hc e he hb] with N hs hw hhalf
  intro m k τ W I J
  obtain ⟨_, _, hm, _, hsize, hk, _⟩ := hs
  have hN : r + 2*m ≤ N := by change 2*r + 4*m ≤ N at hsize; omega
  refine ⟨hm, hk, hw.1, hw.2.1, hN, ?_⟩
  intro L M Q B A U V hT hT1 hM hdiff hL hU hF hQ h1 hQM hLQ hV t ht F
  refine ⟨?_, hhalf t ht ‖A‖ (norm_nonneg _)⟩
  have sub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 τ :=
    fun _ hv => ⟨hv.1, hv.2.trans ht.2⟩
  have hcard : (J.card : ℝ) ≤ W.card := Nat.cast_le.mpr (Finset.card_le_card
    (show J ⊆ W from Finset.sdiff_subset))
  have hF0 : 0 ≤ F := (hw.2.2 t ht).1
  calc
    _ ≤ t * ‖A‖ * ((W.card : ℝ) * e m + (J.card : ℝ) * M₀ * F) :=
      cut_boundary_comparison N m r hm hN L M Q B M₀ t (e m) h0 ht.1 (he m)
        hT hT1 hM hdiff (fun v hv => hL v (sub hv)) (fun v hv => hU v (sub hv))
        (fun x v hv => hF x v (sub hv)) hQ h1 hQM hLQ
        (fun y hy v hv => hV y hy v (sub hv))
    _ ≤ t * ‖A‖ * ((W.card : ℝ) * e m + (W.card : ℝ) * M₀ * F) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard h0) hF0))
        (mul_nonneg ht.1 (norm_nonneg _))
    _ = _ := by rw [mul_assoc (W.card : ℝ) M₀, ← mul_add, ← mul_assoc]

end StationaryStates.Common
