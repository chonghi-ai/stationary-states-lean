import StationaryStates.Common.OrbitConvergence

/-! Strong continuity on nonnegative real times, including at zero. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    {T : FiniteSystem d q} (hc : OrbitCauchy T)
    {r : ℕ}

include hiso

theorem orbitApprox_continuous (T : FiniteSystem d q) (A : LocalObs (latticeBox d r) q)
    (H : ℕ) : Continuous (orbitApprox ι T A H) := by
  change Continuous (fun t => orbitApprox ι T A H t)
  by_cases h : r ≤ H
  · have hi : Isometry (ι H) := by
      refine Isometry.of_dist_eq (fun A B => ?_)
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, hiso]
    simp only [orbitApprox, dif_pos h, interiorTrajectory]
    exact hi.continuous.comp (opExp_l2_continuous _ continuous_id continuous_const)
  · simp only [orbitApprox, dif_neg h]
    exact continuous_const

include hcomp hc

theorem orbitLimit_continuousOn_window (A : LocalObs (latticeBox d r) q)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ContinuousOn (orbitLimit ι T A) (Set.Icc 0 t₀) :=
  (orbitLimit_uniform ι hiso hcomp hc A ht₀).continuousOn
    (Eventually.frequently (Eventually.of_forall
      (fun n => (orbitApprox_continuous ι hiso T A n).continuousOn)))

theorem orbitLimit_continuousOn (A : LocalObs (latticeBox d r) q) :
    ContinuousOn (orbitLimit ι T A) (Set.Ici 0) := by
  intro t ht
  have ha : t < t + 1 := lt_add_one _
  have h := orbitLimit_continuousOn_window ι hiso hcomp hc A (le_trans ht ha.le)
    t ⟨ht, ha.le⟩
  exact h.mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ha)))

end StationaryStates.Common
