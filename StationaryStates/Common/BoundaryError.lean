import StationaryStates.Batch25

/-! A L928, B L1563 and L1574. A single replacement on the truncated trajectory. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem local_replacement {ι : Type} [Fintype ι] [DecidableEq ι]
    (G Q : Obs ι →ₗ[ℂ] Obs ι) (A P : Obs ι) (ε M₀ F : ℝ)
    (hε : 0 ≤ ε) (hF : 0 ≤ F) (hP : ‖P‖ ≤ ‖A‖)
    (hQM : ‖Q.toContinuousLinearMap‖ ≤ M₀) (hGQ : ‖(G - Q).toContinuousLinearMap‖ ≤ ε)
    (hQ : ‖Q P‖ ≤ ‖Q.toContinuousLinearMap‖ * ‖A‖ * F) :
    ‖G P‖ ≤ (ε + M₀ * F) * ‖A‖ := by
  have hdiff : ‖(G - Q) P‖ ≤ ε * ‖A‖ :=
    ((G - Q).toContinuousLinearMap.le_opNorm P).trans
      (mul_le_mul hGQ hP (norm_nonneg _) hε)
  calc
    _ = ‖(G - Q) P + Q P‖ := by rw [LinearMap.sub_apply, sub_add_cancel]
    _ ≤ ‖(G - Q) P‖ + ‖Q P‖ := norm_add_le _ _
    _ ≤ ε * ‖A‖ + M₀ * ‖A‖ * F := add_le_add hdiff (hQ.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQM (norm_nonneg A)) hF))
    _ = _ := by ring

theorem boundary_error_uniform {d q : ℕ} {X Y : Finset (Fin d → ℤ)} {h : X ⊆ Y}
    (N m r k : ℕ) (hk : 1 ≤ k) (hsize : r + 2*m*k ≤ N)
    (y : Fin d → ℤ) (hy : y ∉ latticeBox d (N-m))
    (hX : X ⊆ latticeBall m y) (hY : latticeBox d N ⊆ Y)
    (T : ↥(latticeBox d (N-m)) → LocalObs Y q →ₗ[ℂ] LocalObs Y q)
    (G : LocalObs Y q →ₗ[ℂ] LocalObs Y q)
    {Q : LocalObs Y q →ₗ[ℂ] LocalObs Y q}
    (hT : ∀ x, BoxSupported (boundary_inner N m (boundary_radii N m r k hk hsize).1 hY x) (T x))
    (hT1 : ∀ x, T x 1 = 0) (B : LocalObs (latticeBox d r) q)
    (M₀ t ε : ℝ) (hε : 0 ≤ ε) (hM₀ : 0 ≤ M₀) (hM : ∀ x, ‖(T x).toContinuousLinearMap‖ ≤ M₀)
    (hU : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ x, T x) P‖ ≤ ‖P‖)
    (hF : ∀ x, ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport (latticeBox d (N-m)) m) T
        (ballSupport (latticeBox d (N-m)) m x)) P‖ ≤ ‖P‖)
    (hQ : BoxSupported h Q) (h1 : Q 1 = 0)
    (hQM : ‖Q.toContinuousLinearMap‖ ≤ M₀) (hGQ : ‖(G - Q).toContinuousLinearMap‖ ≤ ε)
    (hV : ∀ v ∈ Set.Icc 0 t, ∀ P,
      ‖opExp v (farSum Finset.univ (ballSupport (latticeBox d (N-m)) m) T X) P‖ ≤ ‖P‖) :
    let A := regionEmbed (boundary_input N r (boundary_radii N m r k hk hsize).2 hY) q B
    let U := ∑ x, T x
    let F := ((4 * (m : ℝ) + 1)^d * M₀ * t)^k / (k.factorial : ℝ)
    ∀ u ∈ Set.Icc 0 t, ‖G (opExp u U A)‖ ≤ (ε + M₀ * F) * ‖A‖ := by
  intro A U F u hu
  have ht : 0 ≤ t := hu.1.trans hu.2
  have hF0 : 0 ≤ F := by unfold F; positivity
  refine local_replacement G Q A (opExp u U A) ε M₀ F hε hF0 (hU u hu A) hQM hGQ ?_
  unfold F
  rw [← mul_div_assoc]
  exact boundary_uniform N m r k hk hsize y hy hX hY T hT hT1 B M₀ t hM₀ hM
    hU hF hQ h1 hV u hu

end StationaryStates.Common
