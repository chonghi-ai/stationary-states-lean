import StationaryStates.Common.UcpFar
import StationaryStates.Common.NestedEnergy

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q]
    (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    {D Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ} {R j : ℕ}
omit [NeZero q] in
theorem nestedEnergy_separated (hr : InteractionRange Φ R)
    (hj : R+1 ≤ j) (hx : ∀ y ∈ Y \ D, (j : ℝ) ≤ dist y x)
    (Z : Finset (Fin d → ℤ)) (hz : Z ∈ Y.powerset \ D.powerset) (hn : Φ Z ≠ 0) :
    Z ⊆ Y \ (latticeBall (j-R-1) x ∩ D) := by
  obtain ⟨hzY,hzD⟩ := Finset.mem_sdiff.mp hz
  have hy := Finset.mem_powerset.mp hzY
  obtain ⟨z,hz,hzd⟩ := Finset.not_subset.mp (mt Finset.mem_powerset.mpr hzD)
  intro y hY
  refine Finset.mem_sdiff.mpr ⟨hy hY,fun hm => ?_⟩
  have hball := (mem_latticeBall (j-R-1) x y).mp (Finset.mem_inter.mp hm).1
  have hR := hr Z hn y hY z hz
  have hlow := hx z (Finset.mem_sdiff.mpr ⟨hy hz,hzd⟩)
  have hi : (R:ℝ) + (↑(j-R-1 : ℕ):ℝ) < j := by exact_mod_cast (by omega : R+(j-R-1)<j)
  linarith [dist_triangle z y x]

omit [NeZero q] in
theorem nestedEnergy_kill (hs : SystemSupport T) (h1 : SystemKillsOne T)
    (hr : InteractionRange Φ R) (h : D ⊆ Y) (hx : x ∈ D) (hj : R+1 ≤ j)
    (hd : ∀ y ∈ Y \ D, (j : ℝ) ≤ dist y x) :
    T Y (latticeBall (j-R-1) x ∩ D) x (nestedEnergy Φ h) = 0 := by
  let W := latticeBall (j-R-1) x ∩ D
  have hw : W ⊆ Y := Finset.inter_subset_right.trans h
  have hxW : x ∈ W := Finset.mem_inter.mpr
    ⟨(mem_latticeBall _ _ _).mpr (by simp),hx⟩
  rw [nestedEnergy_sum,map_sum]
  refine Finset.sum_eq_zero fun Z hz => ?_
  by_cases hn : Φ Z = 0
  · simp [ambientInteraction,hn]
  have hZ := nestedEnergy_separated Φ hr hj hd Z hz hn
  have he := supported_kill (hs Y W hw x hxW) (h1 Y W hw x hxW) (regionEmbed hZ q (Φ Z))
  rw [regionEmbed_trans] at he
  rw [ambientInteraction,dif_pos (Finset.mem_powerset.mp (Finset.mem_sdiff.mp hz).1)]
  exact he

end StationaryStates.Common
