import StationaryStates.Common.BoundaryError
import StationaryStates.Common.InteriorComparison

/-! A L925 and the entire boundary contribution at L938. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem full_boundary_comparison {d q : ℕ} (n m k : ℕ) (hk : 1 ≤ k) (hn : 2*m*k ≤ n)
    (L M : ↥(latticeBox d (n-m)) → LocalObs (latticeBox d (n+2*m)) q →ₗ[ℂ]
      LocalObs (latticeBox d (n+2*m)) q)
    (G Q : (Fin d → ℤ) → LocalObs (latticeBox d (n+2*m)) q →ₗ[ℂ] LocalObs (latticeBox d (n+2*m)) q)
    (B : LocalObs (latticeBox d (n-2*m*k)) q)
    (M₀ t ε : ℝ) (hM₀ : 0 ≤ M₀) (hε : 0 ≤ ε)
    (hT : ∀ x, BoxSupported
      (boundary_inner n m (boundary_radii n m (n-2*m*k) k hk (full_depth_size n m k hn).le).1
        (origin_ball_mono (d := d) (Nat.le_add_right n (2*m))) x) (M x))
    (hT1 : ∀ x, M x 1 = 0) (hM : ∀ x, ‖(M x).toContinuousLinearMap‖ ≤ M₀)
    (hdiff : ∀ x, ‖(L x - M x).toContinuousLinearMap‖ ≤ 2 * ε)
    (hL : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ x, L x) P‖ ≤ ‖P‖)
    (hU : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ x, M x) P‖ ≤ ‖P‖)
    (hF : ∀ x, ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport (latticeBox d (n-m)) m) M
        (ballSupport (latticeBox d (n-m)) m x)) P‖ ≤ ‖P‖)
    (hQ : ∀ y, ∀ hy : y ∈ latticeBox d (n+m) \ latticeBox d (n-m),
      BoxSupported (boundary_full_subset n m (Finset.mem_sdiff.mp hy).1) (Q y))
    (h1 : ∀ y ∈ latticeBox d (n+m) \ latticeBox d (n-m), Q y 1 = 0)
    (hQM : ∀ y ∈ latticeBox d (n+m) \ latticeBox d (n-m), ‖(Q y).toContinuousLinearMap‖ ≤ M₀)
    (hGQ : ∀ y ∈ latticeBox d (n+m) \ latticeBox d (n-m), ‖(G y - Q y).toContinuousLinearMap‖ ≤ ε)
    (hG : ∀ y ∈ latticeBox d (n+m) \ latticeBox d (n-m), ‖(G y).toContinuousLinearMap‖ ≤ M₀)
    (hV : ∀ y ∈ latticeBox d (n+m) \ latticeBox d (n-m), ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport (latticeBox d (n-m)) m) M
        (latticeBall m y)) P‖ ≤ ‖P‖) :
    let I := latticeBox d (n-m)
    let J := latticeBox d (n+m) \ I
    let A := regionEmbed (origin_ball_mono (d := d)
      ((Nat.sub_le n (2*m*k)).trans (Nat.le_add_right n (2*m)))) q B
    let U := ∑ x, M x
    let V := ∑ x, L x
    let F := ((4 * (m : ℝ) + 1)^d * M₀ * t)^k / (k.factorial : ℝ)
    ∀ u ∈ Set.Icc 0 t,
      ‖(opExp u V - opExp u U).toContinuousLinearMap‖ ≤ 2 * t * I.card * ε ∧
      ∑ y ∈ J, ‖G y (opExp u V A)‖ ≤
        (J.card : ℝ) * ((2 * M₀ * t * I.card + 1) * ε + M₀ * F) * ‖A‖ := by
  intro I J A U V F u hu
  have hcmp : ‖(opExp u V - opExp u U).toContinuousLinearMap‖ ≤ 2 * t * I.card * ε := by
    simpa only [Fintype.card_coe] using interior_flow_bound L M t ε hε hdiff hL hU u hu
  refine ⟨hcmp, ?_⟩
  rw [mul_assoc (J.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum ?_
  intro y hy
  refine interior_transfer (G y) (opExp u V) (opExp u U) A t ε M₀ F I.card (hG y hy) hcmp ?_
  exact boundary_error_uniform n m (n-2*m*k) k hk (full_depth_size n m k hn).le
    y (Finset.mem_sdiff.mp hy).2 (Finset.Subset.refl (latticeBall m y))
    (origin_ball_mono (d := d) (Nat.le_add_right n (2*m))) M (G y)
    hT hT1 B M₀ t ε hε hM₀ hM hU hF (hQ y hy) (h1 y hy) (hQM y hy) (hGQ y hy)
    (hV y hy) u hu

end StationaryStates.Common
