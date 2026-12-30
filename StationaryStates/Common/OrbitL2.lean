import StationaryStates.Batch52

/-! Square integrability on the positive half-line. The first lemma turns
finite-horizon estimates into the bound in Proposition 9.1. The second
gives pointwise decay by looking at short intervals in the tail. -/
open Filter Topology MeasureTheory
noncomputable section
namespace StationaryStates.Common

theorem orbit_l2_of_finite {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Ici 0))
    {C : ℝ} (hb : ∀ T : ℝ, 1 ≤ T → (∫ t in (0 : ℝ)..T, ‖f t‖^2) ≤ C) :
    IntegrableOn (fun t => ‖f t‖^2) (Set.Ioi (0 : ℝ)) ∧
      (∫ t in Set.Ioi (0 : ℝ), ‖f t‖^2) ≤ C := by
  have hc : ∀ T : ℝ, IntegrableOn (fun t => ‖f t‖^2) (Set.Ioc 0 T) := by
    intro T
    exact ((hf.norm.pow 2).mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hi : IntegrableOn (fun t => ‖f t‖^2) (Set.Ioi (0 : ℝ)) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded C 0 hc tendsto_id ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using hb T hT
  exact ⟨hi, le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)
    ((eventually_ge_atTop 1).mono hb)⟩

theorem orbit_l2_decay {f : ℝ → ℂ} (hf : UniformContinuousOn f (Set.Ici 0))
    (hi : IntegrableOn (fun t => ‖f t‖^2) (Set.Ioi (0 : ℝ))) :
    Tendsto f atTop (𝓝 0) := by
  have hsub : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => ‖f t‖^2) volume a b := by
    intro a b ha hab
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hi.mono_set fun _ hx => ha.trans_lt hx.1)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp hf (ε/2) (half_pos hε)
  have htop : Tendsto (fun t : ℝ => t+δ/2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (δ/2) tendsto_id
  have ht := (intervalIntegral_tendsto_integral_Ioi 0 hi htop).sub
    (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)
  rw [sub_self] at ht
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    ht.eventually (gt_mem_nhds (by positivity : 0 < δ/2 * (ε/2)^2))] with t ht₀ htail
  change (∫ x in (0 : ℝ)..t+δ/2, ‖f x‖^2) - (∫ x in (0 : ℝ)..t, ‖f x‖^2) < _ at htail
  rw [intervalIntegral.integral_interval_sub_left (hsub _ _ le_rfl (by positivity))
    (hsub _ _ le_rfl ht₀)] at htail
  rw [dist_zero_right]
  by_contra! h
  refine htail.not_ge ?_
  have hb : t ≤ t+δ/2 := by linarith
  calc
    _ = ∫ _ in t..t+δ/2, (ε/2)^2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on hb intervalIntegral.intervalIntegrable_const
        (hsub t _ ht₀ hb) ?_
      intro s hs
      have hdist : dist t s < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1,hs.2]
      have hm := hmod t ht₀ s (ht₀.trans hs.1) hdist
      rw [dist_eq_norm] at hm
      exact pow_le_pow_left₀ (half_pos hε).le
        (by linarith only [h, hm, norm_sub_norm_le (f t) (f s)]) _

end StationaryStates.Common
