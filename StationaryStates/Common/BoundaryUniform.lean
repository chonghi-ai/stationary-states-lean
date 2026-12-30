import StationaryStates.Common.BoundaryDepth
import StationaryStates.Common.BoundaryDistance

/-! One horizon for the total flow and every required far flow. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

/-- Uniform finite-box estimate for a test supported inside a boundary ball.
All membership proofs for the generating supports and for the input are derived. -/
theorem boundary_uniform {d q : ℕ} {X Y : Finset (Fin d → ℤ)} {h : X ⊆ Y}
    (N m r k : ℕ) (hk : 1 ≤ k) (hsize : r + 2*m*k ≤ N)
    (y : Fin d → ℤ) (hy : y ∉ latticeBox d (N-m))
    (hX : X ⊆ latticeBall m y) (hY : latticeBox d N ⊆ Y)
    (T : ↥(latticeBox d (N-m)) → LocalObs Y q →ₗ[ℂ] LocalObs Y q)
    {Q : LocalObs Y q →ₗ[ℂ] LocalObs Y q}
    (hT : ∀ x, BoxSupported (boundary_inner N m (boundary_radii N m r k hk hsize).1 hY x) (T x))
    (hT1 : ∀ x, T x 1 = 0) (B : LocalObs (latticeBox d r) q)
    (M₀ t : ℝ) (hM₀ : 0 ≤ M₀) (hM : ∀ x, ‖(T x).toContinuousLinearMap‖ ≤ M₀)
    (hU : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ x, T x) P‖ ≤ ‖P‖)
    (hF : ∀ x, ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport (latticeBox d (N-m)) m) T
        (ballSupport (latticeBox d (N-m)) m x)) P‖ ≤ ‖P‖)
    (hQ : BoxSupported h Q) (h1 : Q 1 = 0)
    (hV : ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport (latticeBox d (N-m)) m) T X) P‖ ≤ ‖P‖) :
    let A := regionEmbed (boundary_input N r (boundary_radii N m r k hk hsize).2 hY) q B
    let U := ∑ x, T x
    ∀ u ∈ Set.Icc 0 t, ‖Q (opExp u U A)‖ ≤ ‖Q.toContinuousLinearMap‖ * ‖A‖ *
      ((4 * (m : ℝ) + 1)^d * M₀ * t)^k / (k.factorial : ℝ) := by
  intro A U u hu
  have hsub : Set.Icc 0 u ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hu.2
  have hr := boundary_radii N m r k hk hsize
  have hsep := boundary_separation N m r k hk hsize hy hX
  have he := lattice_propagation_ball (latticeBox d (N-m)) m
    (boundary_inner N m hr.1 hY) T hT hT1 (boundary_input N r hr.2 hY) B M₀ u hM₀ hM
    (fun v hv => hU v (hsub hv)) (fun x v hv => hF x v (hsub hv)) hQ h1 hu.1
    (fun v hv => hV v (hsub hv)) k hk
    (fun z hz w hw => (hsep z hz w hw).1.trans_lt (hsep z hz w hw).2) y hX
  have hc : 0 ≤ (4 * (m : ℝ) + 1)^d * M₀ := by positivity
  refine he.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hc hu.1) (mul_le_mul_of_nonneg_left hu.2 hc) k)
    (mul_nonneg (norm_nonneg Q.toContinuousLinearMap) (norm_nonneg A))

end StationaryStates.Common
