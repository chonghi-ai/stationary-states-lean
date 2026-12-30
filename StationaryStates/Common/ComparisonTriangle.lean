import StationaryStates.Batch38

/-! B L1577–1580. The exterior cost occurs in just one of the two comparisons. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type} [DecidableEq Ω] [Fintype ι] [DecidableEq ι]

theorem comparison_triangle (I W Z : Finset Ω) (hW : W ⊆ Z) (P R B A : Obs ι)
    (t ε M₀ F D : ℝ) (ht : 0 ≤ t) (hε : 0 ≤ ε) (hM : 0 ≤ M₀) (hF : 0 ≤ F)
    (hP : ‖P - B‖ ≤ t * ‖A‖ * ((Z.card : ℝ) * ε + ((Z \ I).card : ℝ) * M₀ * F + D))
    (hR : ‖R - B‖ ≤ t * ‖A‖ * ((W.card : ℝ) * ε + ((W \ I).card : ℝ) * M₀ * F)) :
    ‖P - R‖ ≤ t * ‖A‖ * (2 * (Z.card : ℝ) * (ε + M₀ * F) + D) := by
  have hc : (W.card : ℝ) ≤ Z.card := Nat.cast_le.mpr (Finset.card_le_card hW)
  have edge (X : Finset Ω) (hx : X ⊆ Z) :
      ((X \ I).card : ℝ) * M₀ * F ≤ (Z.card : ℝ) * M₀ * F := by
    have he : X \ I ⊆ Z := Finset.Subset.trans Finset.sdiff_subset hx
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card he)) hM) hF
  have htri : ‖P - R‖ ≤ ‖P - B‖ + ‖R - B‖ := by
    rw [← sub_add_sub_cancel P B R, norm_sub_rev R B]
    exact norm_add_le _ _
  refine (htri.trans (add_le_add hP hR)).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ht (norm_nonneg _))
  linarith only [edge Z (Finset.Subset.refl Z), edge W hW, mul_le_mul_of_nonneg_right hc hε]

end StationaryStates.Common
