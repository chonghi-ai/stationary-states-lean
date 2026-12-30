import StationaryStates.Batch52

/-! A Proposition 9.1. Compare the accumulated continuous squared defect
directly to the change in relative entropy. There is no measurability
assumption on the derivative. -/
open Filter Topology MeasureTheory
noncomputable section
namespace StationaryStates.Common

theorem antitone_on_time {D E : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt D (E t) (Set.Ici 0) t)
    (hn : ∀ t ∈ Set.Icc 0 T, E t ≤ 0) : D T ≤ D 0 := by
  have h : AntitoneOn D (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht => (hd t ht).continuousWithinAt.mono Set.Icc_subset_Ici_self)
      (fun t ht => (hd t (interior_subset ht)).mono
        (Set.Subset.trans interior_subset Set.Icc_subset_Ici_self))
      (fun t ht => hn t (interior_subset ht))
  exact h (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT

theorem integrated_cost {D E f : ℝ → ℝ} {T m N e c ε : ℝ} {d : ℕ}
    (hT : 0 ≤ T) (hf : ContinuousOn f (Set.Ici 0)) (hm : 0 < m) (hN : N ≤ 2^d*m)
    (he : 0 ≤ e) (h₀ : D 0 ≤ N * e) (h₁ : 0 ≤ D T)
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt D (-(E t)) (Set.Ici 0) t)
    (hb : ∀ t ∈ Set.Icc 0 T, m * f t ≤ 2 * c^2 * E t + m * (2 * ε^2)) :
    (∫ t in (0 : ℝ)..T, f t) ≤ 2^(d+1) * e * c^2 + 2 * ε^2 * T := by
  let g := fun t : ℝ => f (max 0 t)
  have hc : Continuous g := hf.comp_continuous (continuous_const.max continuous_id)
    (fun x => Set.mem_Ici.mpr (le_max_left 0 x))
  let G := fun t => m * (∫ u in (0 : ℝ)..t, g u) + 2 * c^2 * D t - m * (2 * ε^2) * t
  let H := fun t => m * g t + 2 * c^2 * (-E t) - m * (2 * ε^2)
  have hg : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt G (H t) (Set.Ici 0) t := by
    intro t ht
    have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    exact ((hi.hasDerivWithinAt.const_mul m).add ((hd t ht).const_mul _)).sub
      ((hasDerivAt_id' t).const_mul _ |>.hasDerivWithinAt |>.congr_deriv (by simp))
  have hh : G T ≤ G 0 := by
    apply antitone_on_time hT hg
    intro t ht
    unfold H g
    rw [max_eq_right ht.1]
    linarith only [hb t ht]
  have hi : (∫ u in (0 : ℝ)..T, g u) = ∫ u in (0 : ℝ)..T, f u := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hT]
    exact fun u hu => congrArg f (max_eq_right hu.1)
  unfold G at hh
  rw [hi,intervalIntegral.integral_same] at hh
  apply (mul_le_mul_iff_right₀ hm).mp
  have hv := mul_le_mul_of_nonneg_left
    (h₀.trans (mul_le_mul_of_nonneg_right hN he)) (sq_nonneg c)
  rw [pow_succ]
  nlinarith only [hh,hv,mul_nonneg (sq_nonneg c) h₁]

end StationaryStates.Common
