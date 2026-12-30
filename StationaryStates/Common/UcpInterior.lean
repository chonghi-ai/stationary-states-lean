import StationaryStates.Common.UcpBlock

/-! Completely positive interior trajectories between different boxes, and after
inclusion of the output into an arbitrary C-star algebra. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q r H : ℕ} {T : FiniteSystem d q} (hg : ∀ Y D x, GKForm (T Y D x))
    (hr : r ≤ H) {t : ℝ} (ht : 0 ≤ t)

include hg ht in
theorem system_interior_ucp (n : ℕ) :
    let P := opExp t (∑ x ∈ bulkInterior d n, T (latticeBox d n) (latticeBox d n) x)
    IsCP P ∧ P 1 = 1 ∧ ∀ A, ‖P A‖ ≤ ‖A‖ :=
  system_subsum_ucp hg (bulkInterior d n) (latticeBox d n) (fun _ => latticeBox d n) id ht

include hg ht in
theorem interiorTrajectory_cp {ι : Type} [Fintype ι]
    (A : ι → ι → LocalObs (latticeBox d r) q) (hA : (cpBlock A).PosSemidef) :
    (cpBlock (fun i j => interiorTrajectory T (A i j) H hr t)).PosSemidef :=
  (system_interior_ucp hg ht H).1 ι _ (cpBlock_hom (regionEmbed (latticeBox_mono hr) q) A hA)

include hg in
theorem interiorTrajectory_unit (s : ℝ) :
    interiorTrajectory T 1 H hr s = 1 := by
  unfold interiorTrajectory
  rw [map_one]
  exact gkForm_unital (gkForm_sum (bulkInterior d H) _ (fun x _ => hg _ _ x)) s

include hg ht in
theorem interiorTrajectory_cp_ambient {E : Type} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] (φ : LocalObs (latticeBox d H) q →⋆ₐ[ℂ] E)
    {ι : Type} [Fintype ι] (A : ι → ι → LocalObs (latticeBox d r) q)
    (hA : (cpBlock A).PosSemidef) :
    0 ≤ CStarMatrix.ofMatrix (Matrix.of fun i j => φ (interiorTrajectory T (A i j) H hr t)) :=
  cpBlock_positive_ambient φ _ (interiorTrajectory_cp hg hr ht A hA)

end StationaryStates.Common
