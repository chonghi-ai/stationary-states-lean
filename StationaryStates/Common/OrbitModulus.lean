import StationaryStates.Common.OrbitL2
import StationaryStates.Common.OrbitSymmetry

/-! The modulus of continuity of a trajectory on the whole half-line is
controlled by its modulus at the origin. -/
open Filter Topology MeasureTheory
noncomputable section
namespace StationaryStates.Common

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q}
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (hP : QuasiDynamics T P) (ν : QuasiLocal d q →L[ℂ] ℂ)

include hP

theorem quasiFlow_increment (W : QuasiLocal d q) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (P t W) (P s W) ≤ dist (P (t-s) W) W := by
  obtain ⟨_,_,_,ha,_,hcontract,_⟩ := hP
  have he := ha s (t-s) hs (sub_nonneg.mpr hst)
  rw [add_sub_cancel] at he
  rw [he, ContinuousLinearMap.comp_apply, dist_eq_norm, ← map_sub, dist_eq_norm]
  exact ((P s).le_opNorm _).trans ((mul_le_mul_of_nonneg_right
    (hcontract s hs).2.2 (norm_nonneg _)).trans_eq (one_mul _))

theorem quasiFlow_uniform (W : QuasiLocal d q) :
    UniformContinuousOn (fun t => P t W) (Set.Ici 0) := by
  refine Metric.uniformContinuousOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousWithinAt_iff.mp
    (hP.2.2.2.2.1 W 0 Set.self_mem_Ici) ε hε
  have h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → dist s t < δ → dist (P t W) (P s W) < ε := by
    intro s t hs hst hd
    have hu := hh (show t-s ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr hst)
      (by rwa [Real.dist_eq, sub_zero, ← Real.dist_eq, dist_comm])
    rw [hP.2.2.1, ContinuousLinearMap.id_apply] at hu
    exact (quasiFlow_increment hP W hs hst).trans_lt hu
  refine ⟨δ,hδ,fun s hs t ht hd => ?_⟩
  rcases le_total s t with hst | hts
  · exact (dist_comm _ _).trans_lt (h s t hs hst hd)
  · exact h t s ht hts ((dist_comm _ _).trans_lt hd)

theorem quasiFlow_test_uniform (W : QuasiLocal d q) :
    UniformContinuousOn (fun t => ν (P t W)) (Set.Ici 0) :=
  ν.uniformContinuous.comp_uniformContinuousOn (quasiFlow_uniform hP W)

theorem quasiFlow_test_decay (W : QuasiLocal d q)
    (hi : IntegrableOn (fun t => ‖ν (P t W)‖^2) (Set.Ioi (0 : ℝ))) :
    Tendsto (fun t => ν (P t W)) atTop (𝓝 0) :=
  orbit_l2_decay (quasiFlow_test_uniform hP ν W) hi

end StationaryStates.Common
