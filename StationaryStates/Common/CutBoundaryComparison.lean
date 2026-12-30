import StationaryStates.Common.BoundaryError
import StationaryStates.Common.CutComparison

/-! B L1566–1575. The finite comparison uses one local error at each site. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem cut_boundary_comparison {d q : ℕ} (N m r : ℕ) (hm : 1 ≤ m) (hN : r + 2*m ≤ N)
    (L : (Fin d → ℤ) → LocalObs (latticeBox d N) q →ₗ[ℂ] LocalObs (latticeBox d N) q)
    (M : ↥(latticeBox d (N-m)) → LocalObs (latticeBox d N) q →ₗ[ℂ] LocalObs (latticeBox d N) q)
    (Q : (Fin d → ℤ) → LocalObs (latticeBox d N) q →ₗ[ℂ] LocalObs (latticeBox d N) q)
    (B : LocalObs (latticeBox d r) q)
    (M₀ t ε : ℝ) (hM₀ : 0 ≤ M₀) (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hT : ∀ x, BoxSupported
      (boundary_inner N m ((Nat.le_mul_of_pos_left m (by decide : 0 < 2)).trans
        ((Nat.le_add_left (2*m) r).trans hN)) (Finset.Subset.refl (latticeBox d N)) x) (M x))
    (hT1 : ∀ x, M x 1 = 0) (hM : ∀ x, ‖(M x).toContinuousLinearMap‖ ≤ M₀)
    (hdiff : ∀ x : ↥(latticeBox d (N-m)), ‖(L x.val - M x).toContinuousLinearMap‖ ≤ ε)
    (hL : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ x ∈ latticeBox d N, L x) P‖ ≤ ‖P‖)
    (hU : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ x, M x) P‖ ≤ ‖P‖)
    (hF : ∀ x, ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport (latticeBox d (N-m)) m) M
        (ballSupport (latticeBox d (N-m)) m x)) P‖ ≤ ‖P‖)
    (hQ : ∀ y ∈ latticeBox d N \ latticeBox d (N-m), BoxSupported
      (Finset.inter_subset_right (s₁ := latticeBall m y) (s₂ := latticeBox d N)) (Q y))
    (h1 : ∀ y ∈ latticeBox d N \ latticeBox d (N-m), Q y 1 = 0)
    (hQM : ∀ y ∈ latticeBox d N \ latticeBox d (N-m), ‖(Q y).toContinuousLinearMap‖ ≤ M₀)
    (hLQ : ∀ y ∈ latticeBox d N \ latticeBox d (N-m), ‖(L y - Q y).toContinuousLinearMap‖ ≤ ε)
    (hV : ∀ y ∈ latticeBox d N \ latticeBox d (N-m), ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport (latticeBox d (N-m)) m) M
        (latticeBall m y ∩ latticeBox d N)) P‖ ≤ ‖P‖) :
    let k := (N-r)/(2*m)
    let W := latticeBox d N
    let I := latticeBox d (N-m)
    let J := W \ I
    let A := regionEmbed (origin_ball_mono (d := d) ((Nat.le_add_right r (2*m)).trans hN)) q B
    let U := ∑ x, M x
    let V := ∑ x ∈ W, L x
    let F := ((4 * (m : ℝ) + 1)^d * M₀ * t)^k / (k.factorial : ℝ)
    ‖opExp t V A - opExp t U A‖ ≤ t * ‖A‖ * ((W.card : ℝ) * ε + (J.card : ℝ) * M₀ * F) := by
  intro k W I J A U V F
  obtain ⟨hk, hsize, _⟩ := cut_depth_bounds N m r hm hN
  have hi : I ⊆ W := origin_ball_mono (Nat.sub_le N m)
  refine cut_flow_bound I W hi L M A t ε M₀ F ht hε hdiff hL hU ?_
  intro y hy
  exact boundary_error_uniform N m r k hk hsize y (Finset.mem_sdiff.mp hy).2
    (Finset.inter_subset_left (s₁ := latticeBall m y) (s₂ := latticeBox d N))
    (Finset.Subset.refl (latticeBox d N)) M (L y)
    hT hT1 B M₀ t ε hε hM₀ hM hU hF (hQ y hy) (h1 y hy) (hQM y hy) (hLQ y hy) (hV y hy)

end StationaryStates.Common
