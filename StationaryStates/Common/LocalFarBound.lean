import StationaryStates.Common.FiniteSystem

/-! B L744–754. Restrict to the ball of radius j−1 before applying annihilation. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem system_far_bound {d q : ℕ} (T : FiniteSystem d q) (e : ℕ → ℝ)
    (he : ∀ j, 0 ≤ e j) (hs : SystemSupport T) (h1 : SystemKillsOne T)
    (hl : SystemLocality T e) {Y : Finset (Fin d → ℤ)} (N j : ℕ)
    (hW : latticeBox d N ⊆ Y) (hj : 1 ≤ j) (y : Fin d → ℤ) (hy : y ∈ Y)
    (hyj : y ∈ boxShell d N j) (P : LocalObs Y q) (hp : ∃ C, P = regionEmbed hW q C) :
    ‖T Y Y y P‖ ≤ e j * ‖P‖ := by
  let D := latticeBall (j-1) y ∩ Y
  have hD : D ⊆ Y := Finset.inter_subset_right
  have hyD : y ∈ D := Finset.mem_inter.mpr
    ⟨(mem_latticeBall (j-1) y y).mpr (by rw [dist_self]; exact Nat.cast_nonneg _), hy⟩
  have hsep : Disjoint D (latticeBox d N) := by
    refine Finset.disjoint_left.mpr fun x hx hxW => ?_
    have hlow := ((mem_boxShell_iff_distance N j hj y).mp hyj).1 x hxW
    have hhigh := (mem_latticeBall (j-1) y x).mp (Finset.mem_inter.mp hx).1
    rw [dist_comm] at hhigh
    exact (not_lt_of_ge (hlow.trans hhigh)) (Nat.cast_lt.mpr (by omega))
  have haway : ∀ x ∈ Y \ D, (j : ℝ) ≤ dist x y := by
    intro x hx
    obtain ⟨hxY, hxD⟩ := Finset.mem_sdiff.mp hx
    rw [dist_comm x y]
    apply le_of_not_gt
    intro h
    refine hxD (Finset.mem_inter.mpr ⟨(mem_latticeBall_iff_coord (j-1) y x).mpr ?_, hxY⟩)
    intro i
    have hi := (dist_le_pi_dist y x i).trans_lt h
    rw [Int.dist_eq', ← Int.cast_natCast (R := ℝ) j, Int.cast_lt, abs_lt] at hi
    omega
  have hkill : T Y D y P = 0 := by
    obtain ⟨C, rfl⟩ := hp
    have hcomp : latticeBox d N ⊆ Y \ D := fun _ hx =>
      Finset.mem_sdiff.mpr ⟨hW hx, fun hd => Finset.disjoint_left.mp hsep hd hx⟩
    simpa only [regionEmbed_trans] using
      supported_kill (hs Y D hD y hyD) (h1 Y D hD y hyD) (regionEmbed hcomp q C)
  have hdiff := hl Y D Y hD (Finset.Subset.refl Y) y hyD j hj haway
  calc
    _ = ‖(T Y Y y - T Y D y) P‖ := by rw [LinearMap.sub_apply, hkill, sub_zero]
    _ ≤ _ := ((T Y Y y - T Y D y).toContinuousLinearMap.le_opNorm P).trans
      (mul_le_mul hdiff le_rfl (norm_nonneg P) (he j))

end StationaryStates.Common
