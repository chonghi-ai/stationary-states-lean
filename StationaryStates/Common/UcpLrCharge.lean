import StationaryStates.Common.UcpLrCommutator
import StationaryStates.Common.UcpLrDiameter

/-! B v4 L2217–2227. Each new interaction term is counted at a site
outside the smaller volume. All the terms meeting that site are charged
to the same incidence norm. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q R : ℕ} {X Z D Y : Finset (Fin d → ℤ)} {μ J : ℝ}
    {Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q}

theorem lrDoubleSum_diameter (hμ : 0 < μ) (hr : InteractionRange Φ R)
    (hn : Φ Z ≠ 0) {y : Fin d → ℤ} (hy : y ∈ Z) (X D : Finset (Fin d → ℤ)) :
    lrDoubleSum μ X (Z ∩ D) ≤
      ((R : ℝ)+1)^d * Real.exp (μ*R) * (∑ x ∈ X, Real.exp (-μ * dist x y)) := by
  rw [lrDoubleSum, Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => lrWeight_diameter hμ x y
    (fun z hz => hr Z hn y hy z (Finset.mem_inter.mp hz).1)
    ((Finset.card_le_card Finset.inter_subset_left).trans (lrDiameter_card (hr Z hn)))

theorem lr_incidence_sum (hj : SiteStrength Φ J) (μ : ℝ)
    (X D Y : Finset (Fin d → ℤ)) :
    (∑ Z ∈ Y.powerset, ∑ y ∈ Y \ D, (if y ∈ Z then ‖Φ Z‖ else 0) *
      (∑ x ∈ X, Real.exp (-μ * dist x y))) ≤ J * lrDoubleSum μ X (Y \ D) := by
  rw [Finset.sum_comm, lrDoubleSum, Finset.sum_comm (s := X), Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hj Y y) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem lr_interaction_sum (hμ : 0 < μ) (hr : InteractionRange Φ R)
    (hj : SiteStrength Φ J) (X D Y : Finset (Fin d → ℤ)) :
    (∑ Z ∈ Y.powerset \ D.powerset, ‖Φ Z‖ * lrDoubleSum μ X (Z ∩ D)) ≤
      ((R : ℝ)+1)^d * Real.exp (μ*R) * (J * lrDoubleSum μ X (Y \ D)) := by
  let c := ((R : ℝ)+1)^d * Real.exp (μ*R)
  have hc : 0 ≤ c := by unfold c; positivity
  let w := fun (Z : Finset (Fin d → ℤ)) (y : Fin d → ℤ) =>
    (if y ∈ Z then ‖Φ Z‖ else 0) * ∑ x ∈ X, Real.exp (-μ * dist x y)
  have hw (Z : Finset (Fin d → ℤ)) (y : Fin d → ℤ) : 0 ≤ w Z y :=
    mul_nonneg (by split <;> simp) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lr_incidence_sum hj μ X D Y) hc)
  calc
    _ ≤ c * ∑ Z ∈ Y.powerset \ D.powerset, ∑ y ∈ Y \ D, w Z y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun Z hZ => ?_
      by_cases hn : Φ Z = 0
      · rw [hn, norm_zero, zero_mul]
        exact mul_nonneg hc (Finset.sum_nonneg fun y _ => hw Z y)
      obtain ⟨hY,hD⟩ := Finset.mem_sdiff.mp hZ
      obtain ⟨y,hy,hout⟩ := Finset.not_subset.mp (mt Finset.mem_powerset.mpr hD)
      have hy' : y ∈ Y \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hY hy,hout⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun z _ => hw Z z) hy') hc)
      unfold w
      rw [if_pos hy, mul_left_comm c]
      exact mul_le_mul_of_nonneg_left (lrDoubleSum_diameter hμ hr hn hy X D) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun Z _ _ => Finset.sum_nonneg fun y _ => hw Z y)) hc

end StationaryStates.Common
