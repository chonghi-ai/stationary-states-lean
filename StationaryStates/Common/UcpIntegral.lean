import StationaryStates.Common.UcpUniform

/-! Passage under a time integral and a one-sided fundamental theorem.
Continuity is only needed at nonnegative times. -/
noncomputable section
namespace StationaryStates.Common

open Filter MeasureTheory
open scoped Topology

variable {E : Type} [CStarAlgebra E]

theorem uniform_interval_integrals {F : ℕ → ℝ → E} {f : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hF : ∀ n, Continuous (F n)) (hf : ContinuousOn f (Set.Ici 0))
    (hc : TendstoUniformlyOn F f atTop (Set.Icc 0 t)) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..t, F n u) atTop (𝓝 (∫ u in (0 : ℝ)..t, f u)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hp : 0 < t + 1 := by linarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc _ (div_pos hε hp)] with n hn
  have hi : IntervalIntegrable f volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht (hf.mono Set.Icc_subset_Ici_self)
  rw [dist_comm, dist_eq_norm, ← intervalIntegral.integral_sub hi
    ((hF n).intervalIntegrable 0 t)]
  have hh (u : ℝ) (hu : u ∈ Set.uIoc 0 t) : ‖f u - F n u‖ ≤ ε / (t+1) := by
    rw [Set.uIoc_of_le ht] at hu
    rw [← dist_eq_norm]
    exact (hn _ (Set.Ioc_subset_Icc_self hu)).le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans_lt ?_
  rw [sub_zero, abs_of_nonneg ht]
  exact (mul_lt_mul_of_pos_left (by linarith : t < t + 1) (div_pos hε hp)).trans_eq
    (div_mul_cancel₀ ε hp.ne')

theorem positive_orbit_derivative {f g : ℝ → E} (hg : ContinuousOn g (Set.Ici 0))
    (h : ∀ t, 0 ≤ t → f t - f 0 = ∫ u in (0 : ℝ)..t, g u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt f (g t) (Set.Ici 0) t := by
  let G : ℝ → E := fun s => g (max 0 s)
  have hG : Continuous G :=
    hg.comp_continuous (continuous_const.max continuous_id) (fun s => Set.mem_Ici.mpr (le_max_left (0 : ℝ) s))
  have hd := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 t)
    (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt
  have he (s : ℝ) (hs : 0 ≤ s) : f s = (∫ u in (0 : ℝ)..s, G u) + f 0 := by
    rw [← sub_eq_iff_eq_add, h s hs]
    refine intervalIntegral.integral_congr ?_
    intro u hu
    rw [Set.uIcc_of_le hs] at hu
    simp only [G, max_eq_right (show 0 ≤ u from hu.1)]
  exact ((hd.add_const (f 0)).hasDerivWithinAt.congr (fun s hs => he s hs) (he t ht)).congr_deriv
    (congrArg g (max_eq_right ht))

end StationaryStates.Common
