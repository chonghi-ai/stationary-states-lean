import StationaryStates.Common.UcpOscillation
import StationaryStates.Common.SiteLimitModels

/-! Geometry and vanishing used in B Lemma 3.4. No inclusion of the
observable's support in the interaction region is required. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator
open Filter Topology

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (T : FiniteSystem d q) (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M) (hs : SystemSupport T) (h1 : SystemKillsOne T)
    {D Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ} {i : ℕ}

include hiso hcomp hdense hc hb hs h1 in
theorem disjoint_quasiSite_zero (hx : x ∈ D) (h : Disjoint D Y) (A : LocalObs Y q) :
    quasiSite ι T D x (regionToAmbient ι Y A) = 0 := by
  let U := D ∪ Y
  have hD : D ⊆ U := Finset.subset_union_left
  have hY : Y ⊆ U := Finset.subset_union_right
  have hC : Y ⊆ U \ D := fun _ hy =>
    Finset.mem_sdiff.mpr ⟨hY hy, fun hd => Finset.disjoint_left.mp h hd hy⟩
  have hk := supported_kill (hs U D hD x hx) (h1 U D hD x hx) (regionEmbed hC q A)
  rw [regionEmbed_trans] at hk
  rw [← regionToAmbient_comp ι hcomp hY, quasiSite_region ι hiso hcomp hdense T hc hb hx hD,
    hk, map_zero]

theorem farBall_disjoint (hi : 1 ≤ i) (h : ∀ y ∈ Y, (i : ℝ) ≤ dist x y) :
    Disjoint (latticeBall (i-1) x) Y := by
  refine Finset.disjoint_left.mpr fun y hy hy' => ?_
  have he := ((h y hy').trans_eq (dist_comm x y)).trans ((mem_latticeBall (i-1) x y).mp hy)
  exact (not_lt_of_ge he) (Nat.cast_lt.mpr (by omega))

theorem farBall_outside {z : Fin d → ℤ} (hz : z ∉ latticeBall (i-1) x) :
    (i : ℝ) ≤ dist z x := by
  rw [dist_comm]
  by_contra! h
  refine hz ((mem_latticeBall_iff_coord (i-1) x z).mpr ?_)
  intro k
  have hk := (dist_le_pi_dist x z k).trans_lt h
  rw [Int.dist_eq', ← Int.cast_natCast (R := ℝ) i, Int.cast_lt, abs_lt] at hk
  omega

theorem far_oscillation_pair (P Q : E →L[ℂ] E) (p : ℝ)
    (hp : ‖P - Q‖ ≤ p) (hP : P 1 = 0) (hQ : Q 1 = 0) (A : E) (hA : Q A = 0) :
    ‖P A‖ ≤ p * ‖A‖ ∧ ‖P A‖ ≤ p * realOscillation A := by
  have h := realOscillation_bound (P-Q)
    (by rw [ContinuousLinearMap.sub_apply, hP, hQ, sub_zero]) A
  rw [ContinuousLinearMap.sub_apply, hA, sub_zero] at h
  have ho := h.trans (mul_le_mul_of_nonneg_right hp (realOscillation_nonneg A))
  exact ⟨ho.trans (mul_le_mul_of_nonneg_left (realOscillation_le A)
    ((norm_nonneg (P-Q)).trans hp)), ho⟩

end StationaryStates.Common
