import StationaryStates.Common.BoundaryUniform

/-! A L931–933. The outer box contains the full testing ball. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem boundary_full_uniform {d q : ℕ} (n m k : ℕ) (hk : 1 ≤ k) (hn : 2*m*k ≤ n)
    (y : Fin d → ℤ) (hy : y ∈ latticeBox d (n+m) \ latticeBox d (n-m))
    (T : ↥(latticeBox d (n-m)) → LocalObs (latticeBox d (n+2*m)) q →ₗ[ℂ]
      LocalObs (latticeBox d (n+2*m)) q)
    {Q : LocalObs (latticeBox d (n+2*m)) q →ₗ[ℂ] LocalObs (latticeBox d (n+2*m)) q}
    (hT : ∀ x, BoxSupported
      (boundary_inner n m (boundary_radii n m (n-2*m*k) k hk (full_depth_size n m k hn).le).1
        (origin_ball_mono (d := d) (Nat.le_add_right n (2*m))) x) (T x))
    (hT1 : ∀ x, T x 1 = 0) (B : LocalObs (latticeBox d (n-2*m*k)) q)
    (M₀ t : ℝ) (hM₀ : 0 ≤ M₀) (hM : ∀ x, ‖(T x).toContinuousLinearMap‖ ≤ M₀)
    (hU : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ x, T x) P‖ ≤ ‖P‖)
    (hF : ∀ x, ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport (latticeBox d (n-m)) m) T
        (ballSupport (latticeBox d (n-m)) m x)) P‖ ≤ ‖P‖)
    (hQ : BoxSupported (boundary_full_subset n m (Finset.mem_sdiff.mp hy).1) Q)
    (h1 : Q 1 = 0) (hQM : ‖Q.toContinuousLinearMap‖ ≤ M₀)
    (hV : ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport (latticeBox d (n-m)) m) T
        (latticeBall m y)) P‖ ≤ ‖P‖) :
    let A := regionEmbed (origin_ball_mono (d := d)
      ((Nat.sub_le n (2*m*k)).trans (Nat.le_add_right n (2*m)))) q B
    let U := ∑ x, T x
    ∀ u ∈ Set.Icc 0 t, ‖Q (opExp u U A)‖ ≤ M₀ * ‖A‖ *
      ((4 * (m : ℝ) + 1)^d * M₀ * t)^k / (k.factorial : ℝ) := by
  intro A U u hu
  have he := boundary_uniform n m (n-2*m*k) k hk (full_depth_size n m k hn).le
    y (Finset.mem_sdiff.mp hy).2 (Finset.Subset.refl (latticeBall m y))
    (origin_ball_mono (d := d) (Nat.le_add_right n (2*m)))
    T hT hT1 B M₀ t hM₀ hM hU hF hQ h1 hV u hu
  have ht : 0 ≤ t := hu.1.trans hu.2
  exact he.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQM (norm_nonneg A))
      (by positivity)) (Nat.cast_nonneg _))

end StationaryStates.Common
