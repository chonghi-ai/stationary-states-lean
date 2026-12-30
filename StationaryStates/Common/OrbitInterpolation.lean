import StationaryStates.Common.OrbitDifferential

/-! Compare a bounded strongly continuous family Q to a finite exponential.
The derivative relation is required only on the single finite trajectory. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common

variable {E : Type} [CStarAlgebra E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] (Q : ℝ → E →L[ℂ] F)
    {C : ℝ} (hB : ∀ t : ℝ, 0 ≤ t → ‖Q t‖ ≤ C)
    (hC : ∀ x : E, ContinuousOn (fun t => Q t x) (Set.Ici 0))

include hB hC

theorem orbit_comparison_bound (L : E →L[ℂ] E) (A : E) (G : E → E) (δ : ℝ)
    (t : ℝ) (ht : 0 ≤ t)
    (hD : ∀ u ∈ Set.Ico 0 t, let B := ambientExp L (t-u) A
      HasDerivWithinAt (fun v => Q v B) (Q u (G B)) (Set.Ici u) u)
    (hδ : ∀ v ∈ Set.Icc 0 t, let B := ambientExp L v A
      ‖G B - L B‖ ≤ δ) :
    ‖Q t A - Q 0 (ambientExp L t A)‖ ≤ C * δ * t := by
  let B := fun u => ambientExp L (t-u) A
  let f := fun u => Q u (B u)
  let f' := fun u => Q u (G (B u) - L (B u))
  have hcont : ContinuousOn f (Set.Icc 0 t) := by
    intro u hu
    exact orbit_apply_tendsto Q hB hC hu.1 (nhdsWithin_mono u Set.Icc_subset_Ici_self)
      (orbit_reverse_derivative L A t u).continuousAt.continuousWithinAt
  have hder : ∀ u ∈ Set.Ico 0 t, HasDerivWithinAt f (f' u) (Set.Ici u) u := by
    intro u hu
    have h := orbit_apply_derivative Q hB hC hu.1 (B := B) (hD u hu)
      (orbit_reverse_derivative L A t u)
    unfold f'
    rw [sub_eq_neg_add, map_add]
    exact h
  have hle : ∀ u ∈ Set.Ico 0 t, ‖f' u‖ ≤ C * δ := by
    intro u hu
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hB u hu.1)
    have h' := hδ (t-u) ⟨sub_nonneg.mpr hu.2.le, sub_le_self _ hu.1⟩
    exact ((Q u).le_of_opNorm_le (hB u hu.1) _).trans (mul_le_mul_of_nonneg_left h' hC0)
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hder hle t ⟨ht, le_rfl⟩
  simpa only [f, B, sub_self, sub_zero, ambientExp_zero, ContinuousLinearMap.id_apply] using h

end StationaryStates.Common
