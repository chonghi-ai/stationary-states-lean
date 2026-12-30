import StationaryStates.Common.OrbitConvergence

/-! Independence of the representing box, linearity, and the initial value. -/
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

theorem interiorTrajectory_embed {s H : ℕ} (h : r ≤ s) (hs : s ≤ H)
    (A : LocalObs (latticeBox d r) q) (t : ℝ) :
    interiorTrajectory T (regionEmbed (latticeBox_mono h) q A) H hs t =
      interiorTrajectory T A H (h.trans hs) t := by
  unfold interiorTrajectory
  rw [regionEmbed_trans]

include hiso hcomp hc

theorem orbitLimit_embed {s : ℕ} (h : r ≤ s) (A : LocalObs (latticeBox d r) q)
    {t : ℝ} (ht : 0 ≤ t) :
    orbitLimit ι T (regionEmbed (latticeBox_mono h) q A) t = orbitLimit ι T A t := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (orbitLimit_tendsto ι hiso hcomp hc _ ht) (orbitLimit_tendsto ι hiso hcomp hc _ ht) ?_
  filter_upwards [eventually_ge_atTop s] with H hs
  rw [orbitApprox_of_le ι _ hs, orbitApprox_of_le ι _ (h.trans hs), interiorTrajectory_embed h hs]

theorem orbitLimit_add (A B : LocalObs (latticeBox d r) q) {t : ℝ} (ht : 0 ≤ t) :
    orbitLimit ι T (A + B) t = orbitLimit ι T A t + orbitLimit ι T B t := by
  refine tendsto_nhds_unique_of_eventuallyEq (orbitLimit_tendsto ι hiso hcomp hc _ ht)
    ((orbitLimit_tendsto ι hiso hcomp hc A ht).add (orbitLimit_tendsto ι hiso hcomp hc B ht)) ?_
  filter_upwards [eventually_ge_atTop r] with H h
  simp only [orbitApprox_of_le ι _ h, interiorTrajectory, map_add]

theorem orbitLimit_smul (z : ℂ) (A : LocalObs (latticeBox d r) q) {t : ℝ} (ht : 0 ≤ t) :
    orbitLimit ι T (z • A) t = z • orbitLimit ι T A t := by
  refine tendsto_nhds_unique_of_eventuallyEq (orbitLimit_tendsto ι hiso hcomp hc _ ht)
    (tendsto_const_nhds.smul (orbitLimit_tendsto ι hiso hcomp hc A ht)) ?_
  filter_upwards [eventually_ge_atTop r] with H h
  simp only [orbitApprox_of_le ι _ h, interiorTrajectory, map_smul]

theorem orbitLimit_zero (A : LocalObs (latticeBox d r) q) : orbitLimit ι T A 0 = ι r A := by
  refine tendsto_nhds_unique_of_eventuallyEq (orbitLimit_tendsto ι hiso hcomp hc _ le_rfl)
    tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop r] with H h
  rw [orbitApprox_of_le ι A h, interiorTrajectory, opExp_zero, LinearMap.id_apply, hcomp h]

end StationaryStates.Common
