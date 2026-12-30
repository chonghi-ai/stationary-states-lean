import StationaryStates.Common.SystemTransport

/-! A single locality assumption gives both ball replacements. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {Y D : Finset (Fin d → ℤ)}

theorem center_in_ball (m : ℕ) (x : Fin d → ℤ) : x ∈ latticeBall m x :=
  (mem_latticeBall m x x).mpr (by simp)

theorem system_ball_difference (T : FiniteSystem d q) (e : ℕ → ℝ) (hl : SystemLocality T e)
    (m : ℕ) (hm : 1 ≤ m) (hD : D ⊆ Y) (x : Fin d → ℤ) (hB : latticeBall m x ⊆ D) :
    ‖(T Y D x - T Y (latticeBall m x) x).toContinuousLinearMap‖ ≤ e m :=
  hl Y _ D hB hD x (center_in_ball m x) m hm fun z hz =>
    le_of_not_gt fun h => (Finset.mem_sdiff.mp hz).2 ((mem_latticeBall m x z).mpr h.le)

theorem system_cut_difference (T : FiniteSystem d q) (e : ℕ → ℝ) (hl : SystemLocality T e)
    (N m : ℕ) (hm : 1 ≤ m) (hW : latticeBox d N ⊆ Y) (y : Fin d → ℤ)
    (hy : y ∈ latticeBox d N) :
    ‖(T Y (latticeBox d N) y -
      T Y (latticeBall m y ∩ latticeBox d N) y).toContinuousLinearMap‖ ≤ e m :=
  hl Y _ _ Finset.inter_subset_right hW y (Finset.mem_inter.mpr ⟨center_in_ball m y, hy⟩)
    m hm fun z hz => (boundary_cut_far N m y z hz).le

theorem system_interior_range (T : FiniteSystem d q) (hcomp : SystemCompatible T)
    (N m r : ℕ) (hmN : m ≤ N) (hrN : r ≤ N) (hW : latticeBox d N ⊆ Y)
    (B : LocalObs (latticeBox d r) q) (u : ℝ) :
    let I := latticeBox d (N-m)
    let A := regionEmbed (boundary_input N r hrN hW) q B
    let M := fun x : ↥I => T Y (latticeBall m x.val) x.val
    ∃ C, opExp u (∑ x, M x) A = regionEmbed hW q C := by
  intro I A M
  refine system_flow_range T hcomp hW Finset.univ (fun x : ↥I => latticeBall m x.val)
    (fun x => x.val) (fun x _ => interior_ball_subset N m hmN x.property)
    (fun x _ => center_in_ball _ _) u A ?_
  exact ⟨regionEmbed (origin_ball_mono hrN) q B, (regionEmbed_trans (origin_ball_mono hrN) hW B).symm⟩

end StationaryStates.Common
