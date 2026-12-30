import StationaryStates.Common.BoundaryUniform

/-! B L1531, L1546–1552 and L1572–1576. Only the testing support is clipped. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem boundary_cut_uniform {d q : ℕ} (N m r : ℕ) (hm : 1 ≤ m) (hN : r + 2*m ≤ N)
    (y : Fin d → ℤ) (hy : y ∈ latticeBox d N \ latticeBox d (N-m))
    (T : ↥(latticeBox d (N-m)) → LocalObs (latticeBox d N) q →ₗ[ℂ] LocalObs (latticeBox d N) q)
    {Q : LocalObs (latticeBox d N) q →ₗ[ℂ] LocalObs (latticeBox d N) q}
    (hT : ∀ x, BoxSupported
      (boundary_inner N m ((Nat.le_mul_of_pos_left m (by decide : 0 < 2)).trans
        ((Nat.le_add_left (2*m) r).trans hN)) (Finset.Subset.refl (latticeBox d N)) x) (T x))
    (hT1 : ∀ x, T x 1 = 0) (B : LocalObs (latticeBox d r) q)
    (M₀ t : ℝ) (hM₀ : 0 ≤ M₀) (hM : ∀ x, ‖(T x).toContinuousLinearMap‖ ≤ M₀)
    (hU : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ x, T x) P‖ ≤ ‖P‖)
    (hF : ∀ x, ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport (latticeBox d (N-m)) m) T
        (ballSupport (latticeBox d (N-m)) m x)) P‖ ≤ ‖P‖)
    (hQ : BoxSupported (Finset.inter_subset_right (s₁ := latticeBall m y)
      (s₂ := latticeBox d N)) Q) (h1 : Q 1 = 0)
    (hV : ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport (latticeBox d (N-m)) m) T
        (latticeBall m y ∩ latticeBox d N)) P‖ ≤ ‖P‖) :
    let k := (N-r)/(2*m)
    let X := latticeBall m y ∩ latticeBox d N
    let A := regionEmbed (origin_ball_mono (d := d) ((Nat.le_add_right r (2*m)).trans hN)) q B
    let U := ∑ x, T x
    (∀ z ∈ latticeBox d N \ X, (m : ℝ) < dist z y) ∧
    ∀ u ∈ Set.Icc 0 t, ‖Q (opExp u U A)‖ ≤ ‖Q.toContinuousLinearMap‖ * ‖A‖ *
      ((4 * (m : ℝ) + 1)^d * M₀ * t)^k / (k.factorial : ℝ) := by
  intro k X A U
  obtain ⟨hk, hsize, _⟩ := cut_depth_bounds N m r hm hN
  refine ⟨boundary_cut_far N m y, ?_⟩
  exact boundary_uniform N m r k hk hsize y (Finset.mem_sdiff.mp hy).2
    (show X ⊆ latticeBall m y from Finset.inter_subset_left)
    (Finset.Subset.refl (latticeBox d N)) T hT hT1 B M₀ t hM₀ hM hU hF hQ h1 hV

end StationaryStates.Common
