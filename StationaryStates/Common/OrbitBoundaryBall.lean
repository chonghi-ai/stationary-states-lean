import StationaryStates.Batch52

/-! A comparison with no additional locality charge at the test ball.
The single charge for the infinite site will be taken after embedding. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

theorem orbit_ball_transfer {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q S R : Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι) (t ε M F : ℝ) (c : ℕ)
    (hQ : ‖Q.toContinuousLinearMap‖ ≤ M)
    (hSR : ‖(S - R).toContinuousLinearMap‖ ≤ 2 * t * (c : ℝ) * ε)
    (hR : ‖Q (R A)‖ ≤ (0 + M * F) * ‖A‖) :
    ‖Q (S A)‖ ≤ (2 * M * t * c * ε + M * F) * ‖A‖ := by
  have hA : ‖(S - R) A‖ ≤ 2 * t * (c : ℝ) * ε * ‖A‖ :=
    ((S - R).toContinuousLinearMap.le_opNorm A).trans
      (mul_le_mul_of_nonneg_right hSR (norm_nonneg A))
  calc
    _ = ‖Q ((S - R) A) + Q (R A)‖ := by rw [← map_add, LinearMap.sub_apply, sub_add_cancel]
    _ ≤ ‖Q ((S - R) A)‖ + ‖Q (R A)‖ := norm_add_le _ _
    _ ≤ M * (2 * t * (c : ℝ) * ε * ‖A‖) + (0 + M * F) * ‖A‖ :=
      add_le_add ((Q.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul hQ hA (norm_nonneg _) ((norm_nonneg Q.toContinuousLinearMap).trans hQ))) hR
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem orbit_ball_boundary {d q : ℕ} (T : FiniteSystem d q)
    (hs : SystemSupport T) (h1 : SystemKillsOne T)
    {M₀ : ℝ} (hb : SystemBound T M₀) (hM₀ : 0 ≤ M₀)
    {e : ℕ → ℝ} (hl : SystemLocality T e) (he : ∀ j, 0 ≤ e j)
    (hg : ∀ Y D x, GKForm (T Y D x))
    {n m k r : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hsize : r + 2*m*k ≤ n)
    (y : Fin d → ℤ) (hy : y ∈ latticeBox d (n+m) \ latticeBox d (n-m))
    (A : LocalObs (latticeBox d r) q) {t u : ℝ} (hu : u ∈ Set.Icc 0 t) :
    let I := latticeBox d (n-m)
    let W := latticeBox d n
    let Y := latticeBox d (n+2*m)
    let L := ∑ x ∈ I, T Y W x
    let Q := T Y (latticeBall m y) y
    let B := regionEmbed (latticeBox_mono (d := d)
      ((boundary_radii n m r k hk hsize).2.trans (Nat.le_add_right n (2*m)))) q A
    ‖Q (opExp u L B)‖ ≤
      (2 * M₀ * t * (I.card : ℝ) * e m + M₀ * boundaryWeight d m M₀ t k) * ‖B‖ := by
  intro I W Y L Q B
  let M := fun x : ↥I => T Y (latticeBall m x.val) x.val
  let V := fun x : ↥I => T Y W x.val
  have hW : W ⊆ Y := latticeBox_mono (Nat.le_add_right n (2*m))
  have hI (x : ↥I) : latticeBall m x.val ⊆ W :=
    interior_ball_subset n m (boundary_radii n m r k hk hsize).1 x.property
  have hY (x : ↥I) : latticeBall m x.val ⊆ Y := Finset.Subset.trans (hI x) hW
  have hyY : latticeBall m y ⊆ Y := boundary_full_subset n m (Finset.mem_sdiff.mp hy).1
  have hQ : ‖Q.toContinuousLinearMap‖ ≤ M₀ := hb Y _ hyY y (center_in_ball _ _)
  have hL : L = ∑ x, V x := (Finset.sum_coe_sort I (T Y W)).symm
  have hdiff (x : ↥I) : ‖(V x - M x).toContinuousLinearMap‖ ≤ 2 * e m :=
    (system_ball_difference T e hl m hm hW x.val (hI x)).trans (by linarith only [he m])
  obtain ⟨_, _, hU, hF, hFQ, _⟩ := system_gk_contracts hg n m Y I t
  have hV (v : ℝ) (hv : v ∈ Set.Icc 0 t) (P : LocalObs Y q) :
      ‖opExp v (∑ x, V x) P‖ ≤ ‖P‖ :=
    (system_subsum_ucp hg (Finset.univ : Finset ↥I) Y (fun _ => W) Subtype.val hv.1).2.2 P
  have hdiff' := interior_flow_bound V M t (e m) (he m) hdiff hV hU u hu
  rw [Fintype.card_coe] at hdiff'
  rw [hL]
  refine orbit_ball_transfer Q _ (opExp u (∑ x, M x)) B t (e m) M₀
    (boundaryWeight d m M₀ t k) I.card hQ hdiff' ?_
  exact boundary_error_uniform n m r k hk hsize y (Finset.mem_sdiff.mp hy).2
    (Finset.Subset.refl _) hW M Q
    (fun x => hs Y _ (hY x) _ (center_in_ball _ _))
    (fun x => h1 Y _ (hY x) _ (center_in_ball _ _))
    A M₀ t 0 le_rfl hM₀ (fun x => hb Y _ (hY x) _ (center_in_ball _ _)) hU hF
    (hs Y _ hyY y (center_in_ball _ _)) (h1 Y _ hyY y (center_in_ball _ _)) hQ
    (by change ‖(Q - Q).toContinuousLinearMap‖ ≤ 0; rw [sub_self, map_zero]; exact (@norm_zero (LocalObs Y q →L[ℂ] LocalObs Y q) _).le) (hFQ y hy) u hu

end StationaryStates.Common
