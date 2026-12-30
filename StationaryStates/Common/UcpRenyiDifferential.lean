import StationaryStates.Common.UcpRenyiDerivative

/-! B v4 L1884–1893. Right comparison at the initial time, followed by
integration of the differential inequality on the nonnegative half-line. -/
noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Topology

theorem exp_decay_deriv_zero {f : ℝ → ℝ} {a k : ℝ} (hf : HasDerivAt f a 0)
    (hb : ∀ t : ℝ, 0 ≤ t → f t ≤ Real.exp (-k*t) * f 0) : a ≤ -k * f 0 := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-k*t) * f 0) (-k * f 0) 0 := by
    simpa only [mul_zero, mul_one, Real.exp_zero, one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).const_mul (-k)).exp.mul_const (f 0))
  refine le_of_tendsto_of_tendsto hf.tendsto_slope_zero_right he.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [smul_eq_mul, smul_eq_mul, zero_add, mul_zero, Real.exp_zero, one_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (hb t ht'.le) le_rfl) (by positivity)

theorem exp_decay_of_deriv (f : ℝ → ℝ) (k : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → ∃ a, HasDerivAt f a t ∧ a ≤ -k * f t)
    (t : ℝ) (ht : 0 ≤ t) : f t ≤ Real.exp (-k*t) * f 0 := by
  let g := fun u : ℝ => Real.exp (k*u) * f u
  have hd (u : ℝ) (hu : 0 ≤ u) : ∃ w : ℝ, HasDerivAt g w u ∧ w ≤ 0 := by
    obtain ⟨a,ha,hle⟩ := h u hu
    refine ⟨_, (((hasDerivAt_id' u).const_mul k).exp.mul ha), ?_⟩
    rw [mul_one]
    linarith only [mul_le_mul_of_nonneg_left hle (Real.exp_pos (k*u)).le]
  have hm : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · intro u hu
      obtain ⟨_,ha,_⟩ := hd u hu
      exact ha.continuousAt.continuousWithinAt
    · intro u hu
      obtain ⟨_,ha,_⟩ := hd u (interior_subset hu)
      exact ha.differentiableAt.differentiableWithinAt
    · intro u hu
      obtain ⟨_,ha,hb⟩ := hd u (interior_subset hu)
      rwa [ha.deriv]
  have he := hm Set.self_mem_Ici ht ht
  rw [neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
  simpa only [g, mul_zero, Real.exp_zero, one_mul] using he

end StationaryStates.Common
