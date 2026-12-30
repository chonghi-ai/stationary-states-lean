import StationaryStates.Common.SystemBalls
import StationaryStates.Common.LocalFarBound
import StationaryStates.Common.ComparisonContracts

/-! Both comparisons use the same local system, including at distant sites. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000 in
theorem system_outer_comparison (d q r : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (M₀ K c : ℝ) (hM₀ : 2 ≤ M₀) (hK : 0 < K) (hc : 0 < c)
    (e : ℕ → ℝ) (_hmono : Antitone e) (he : ∀ j, 0 ≤ e j)
    (hb : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c * j))
    (N m : ℕ) (hm : 1 ≤ m) (hN : r + 2*m ≤ N)
    (Y S : Finset (Fin d → ℤ)) (hY : latticeBox d (N+2*m) ⊆ Y)
    (hS : latticeBox d (N+m) ⊆ S) (hSY : S ⊆ Y)
    (T : FiniteSystem d q) (hs : SystemSupport T) (h1 : SystemKillsOne T)
    (hM : SystemBound T M₀) (hcomp : SystemCompatible T) (hl : SystemLocality T e)
    (B : LocalObs (latticeBox d r) q) (t : ℝ) (ht : 0 ≤ t)
    (hflow : ComparisonContracts T N m Y S t) :
    let I := latticeBox d (N-m)
    let W := latticeBox d N
    let Z := latticeBox d (N+m)
    let hW : W ⊆ Y := Finset.Subset.trans (origin_ball_mono (Nat.le_add_right N m))
      (Finset.Subset.trans hS hSY)
    let A := regionEmbed (boundary_input N r ((Nat.le_add_right r (2*m)).trans hN) hW) q B
    let M := fun x : ↥I => T Y (latticeBall m x.val) x.val
    let U := ∑ x, M x
    let V_S := ∑ y ∈ S, T Y Y y
    let V_N := ∑ y ∈ W, T Y W y
    let k := (N-r)/(2*m)
    let F := boundaryWeight d m M₀ t k
    let D₂ := shellD2 d N m e
    Summable (shellTailTerm d N m e) ∧
    ‖opExp t V_S A - opExp t U A‖ ≤
      t * ‖A‖ * ((Z.card : ℝ) * e m + ((Z \ I).card : ℝ) * M₀ * F + D₂) ∧
    ‖opExp t V_N A - opExp t U A‖ ≤
      t * ‖A‖ * ((W.card : ℝ) * e m + ((W \ I).card : ℝ) * M₀ * F) ∧
    ‖opExp t V_S A - opExp t V_N A‖ ≤
      t * ‖A‖ * (2 * (Z.card : ℝ) * (e m + M₀ * F) + D₂) := by
  intro I W Z hW A M U V_S V_N k F D₂
  obtain ⟨hG, hL, hU, hF, hFQ, hFR⟩ := hflow
  have hmN : m ≤ N := by omega
  have hi (x : ↥I) : latticeBall m x.val ⊆ W := interior_ball_subset N m hmN x.property
  have hiY (x : ↥I) : latticeBall m x.val ⊆ Y := Finset.Subset.trans (hi x) hW
  have hz (y) (hy : y ∈ Z \ I) : latticeBall m y ⊆ Y :=
    Finset.Subset.trans (boundary_full_subset N m (Finset.mem_sdiff.mp hy).1) hY
  have hr (y : Fin d → ℤ) : latticeBall m y ∩ W ⊆ Y :=
    Finset.Subset.trans Finset.inter_subset_right hW
  have hmem (y) (hy : y ∈ W \ I) : y ∈ latticeBall m y ∩ W :=
    Finset.mem_inter.mpr ⟨center_in_ball m y, (Finset.mem_sdiff.mp hy).1⟩
  have hYY := Finset.Subset.refl Y
  refine finite_outer_comparison d q N m r hd hq hm hN Y S hY hS hSY (T Y Y) (T Y W) M
    (fun y => T Y (latticeBall m y) y) (fun y => T Y (latticeBall m y ∩ W) y)
    B t M₀ K c ht hM₀ hK hc e he hb
    (fun x => hs Y _ (hiY x) _ (center_in_ball _ _))
    (fun x => h1 Y _ (hiY x) _ (center_in_ball _ _))
    (fun x => hM Y _ (hiY x) _ (center_in_ball _ _))
    (fun x => system_ball_difference T e hl m hm hYY x.val (hiY x))
    (fun x => system_ball_difference T e hl m hm hW x.val (hi x))
    hG hL hU hF
    (fun y hy => hs Y _ (hz y hy) y (center_in_ball _ _))
    (fun y hy => h1 Y _ (hz y hy) y (center_in_ball _ _))
    (fun y hy => hM Y _ (hz y hy) y (center_in_ball _ _))
    (fun y hy => system_ball_difference T e hl m hm hYY y (hz y hy)) hFQ
    (fun y hy => hs Y _ (hr y) y (hmem y hy))
    (fun y hy => h1 Y _ (hr y) y (hmem y hy))
    (fun y hy => hM Y _ (hr y) y (hmem y hy))
    (fun y hy => system_cut_difference T e hl N m hm hW y (Finset.mem_sdiff.mp hy).1)
    hFR ?_
  intro j hj y hy u hu
  obtain ⟨hyS, hyj⟩ := Finset.mem_inter.mp hy
  exact (system_far_bound T e he hs h1 hl N j hW (by omega) y (hSY hyS) hyj _
    (system_interior_range T hcomp N m r hmN (by omega) hW B u)).trans
      (mul_le_mul_of_nonneg_left (hU u hu A) (he j))

end StationaryStates.Common
