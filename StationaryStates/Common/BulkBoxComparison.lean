import StationaryStates.Common.BulkInteriorEstimate

/-! A L888–905 and L914–942. Finite-box estimates and a scalar, strictly exterior tail. -/
open Filter
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

/-- The cutoff depends on the scales, before any choice of maps or time.
The exterior data may be chosen separately at each time. -/
theorem bulk_box_comparison (d q : ℕ) (hd : 1 ≤ d) (_hq : 1 ≤ q)
    (M₀ t₀ : ℝ) (hM₀ : 2 ≤ M₀) (_ht₀ : 1 ≤ t₀)
    (K c : ℝ) (hK : 0 < K) (hc : 0 < c) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j)) :
    ∀ᶠ n : ℕ in atTop,
    let m := logCutoff n
    let k := bulkSteps d n
    let W := latticeBox d (n+2*m)
    let I := bulkInterior d n
    let J := bulkBoundary d n
    1 ≤ m ∧ ∃ hk : 1 ≤ k, ∃ hn : 2*m*k ≤ n,
    ∀ (L M : ↥I → LocalObs W q →ₗ[ℂ] LocalObs W q)
      (G Q : (Fin d → ℤ) → LocalObs W q →ₗ[ℂ] LocalObs W q)
      (B : LocalObs (latticeBox d (n-2*m*k)) q),
    let A := regionEmbed (origin_ball_mono (d := d)
      ((Nat.sub_le n (2*m*k)).trans (Nat.le_add_right n (2*m)))) q B
    let U := ∑ x, M x
    let V := ∑ x, L x
    (∀ x, BoxSupported
      (boundary_inner n m (boundary_radii n m (n-2*m*k) k hk (full_depth_size n m k hn).le).1
        (origin_ball_mono (d := d) (Nat.le_add_right n (2*m))) x) (M x)) →
    (∀ x, M x 1 = 0) →
    (∀ x, ‖(M x).toContinuousLinearMap‖ ≤ M₀) →
    (∀ x : ↥I, ‖(L x - G x.val).toContinuousLinearMap‖ ≤ e m) →
    (∀ x : ↥I, ‖(G x.val - M x).toContinuousLinearMap‖ ≤ e m) →
    (∀ v ∈ Set.Icc 0 t₀, ∀ P, ‖opExp v V P‖ ≤ ‖P‖) →
    (∀ v ∈ Set.Icc 0 t₀, ∀ P, ‖opExp v U P‖ ≤ ‖P‖) →
    (∀ x, ∀ v ∈ Set.Icc 0 t₀, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport I m) M (ballSupport I m x)) P‖ ≤ ‖P‖) →
    (∀ y, ∀ hy : y ∈ J, BoxSupported
      (boundary_full_subset n m (Finset.mem_sdiff.mp hy).1) (Q y)) →
    (∀ y ∈ J, Q y 1 = 0) →
    (∀ y ∈ J, ‖(Q y).toContinuousLinearMap‖ ≤ M₀) →
    (∀ y ∈ J, ‖(G y - Q y).toContinuousLinearMap‖ ≤ e m) →
    (∀ y ∈ J, ‖(G y).toContinuousLinearMap‖ ≤ M₀) →
    (∀ y ∈ J, ∀ v ∈ Set.Icc 0 t₀, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport I m) M (latticeBall m y)) P‖ ≤ ‖P‖) →
    ∀ u ∈ Set.Icc 0 t₀, ∀ f : (Fin d → ℤ) → ℝ, (∀ y, 0 ≤ f y) →
    (∀ j : ℕ, m < j → ∀ y ∈ boxShell d n j, f y ≤ e j * ‖A‖) →
    Summable (outerError d n m f) ∧
      (∑ x : ↥I, ‖(L x - G x.val) (opExp u V A)‖) +
      (∑ y ∈ J, ‖G y (opExp u V A)‖) + (∑' y, outerError d n m f y) ≤
      bulkDelta d M₀ t₀ e n * ‖A‖ := by
  have h0 : 0 ≤ M₀ := by linarith only [hM₀]
  have hmoment := decay_moment d K c hK hc e he hb
  filter_upwards [bulkSteps_bounds d hd, bulk_depth_eventually d hd] with n hs hz
  intro m k W I J
  have hk : 1 ≤ k := hs.1.trans hs.2.1
  refine ⟨hs.1, hk, hz.1, ?_⟩
  intro L M G Q B A U V hT hT1 hM hLG hGM hL hU hF hQ h1 hQM hGQ hG hV u hu f hf hsite
  have hdif := bulk_local_difference L (fun x => G x.val) M (e m) hLG hGM
  have hi := bulk_interior_sum L (fun x => G x.val) (e m) t₀ (he m) hLG hL A u hu
  rw [Fintype.card_coe] at hi
  have hj := (full_boundary_comparison n m k hk hz.1 L M G Q B M₀ t₀ (e m) h0 (he m)
    hT hT1 hM hdif hL hU hF hQ h1 hQM hGQ hG hV u hu).2
  obtain ⟨_, hout, hfar⟩ := far_tail_bound d n m hd ‖A‖ e f (norm_nonneg _) he hf hmoment hsite
  refine ⟨hout, (add_le_add (add_le_add hi hj) hfar).trans_eq ?_⟩
  rw [bulkDelta, add_mul _ _ ‖A‖, add_mul _ _ ‖A‖, add_right_comm]
  rfl

end StationaryStates.Common
