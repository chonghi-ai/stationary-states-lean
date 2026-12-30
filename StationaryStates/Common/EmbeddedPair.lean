import StationaryStates.Common.RegionIsometry

/-! Comparing two finite-volume approximations through one common observable. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {Ω : Type} [DecidableEq Ω] {X W Y : Finset Ω} {q : ℕ}

theorem embedded_pair_bound (g : X ⊆ W) (h : W ⊆ Y) (hq : 1 ≤ q)
    (B : LocalObs X q) (P : LocalObs W q) (R : LocalObs Y q) (δ a : ℝ)
    (hP : ‖P - regionEmbed g q B‖ ≤ δ * a)
    (hR : ‖R - regionEmbed (g.trans h) q B‖ ≤ δ * a) :
    ‖regionEmbed h q P - R‖ ≤ 2 * δ * a := by
  rw [← dist_eq_norm] at hP hR ⊢
  calc
    _ ≤ dist (regionEmbed h q P) (regionEmbed h q (regionEmbed g q B)) +
        dist (regionEmbed h q (regionEmbed g q B)) R := dist_triangle _ _ _
    _ ≤ δ * a + δ * a := by
      rw [regionEmbed_dist h hq, regionEmbed_trans, dist_comm _ R]
      exact add_le_add hP hR
    _ = 2 * δ * a := by ring

end StationaryStates.Common
