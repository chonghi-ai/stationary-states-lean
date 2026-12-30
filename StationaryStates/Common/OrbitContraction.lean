import StationaryStates.Common.OrbitLinear

/-! Preservation of the identity, contractivity, and the local operator. -/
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
    (hg : ∀ Y D x, GKForm (T Y D x)) (hq : 1 ≤ q)

include hg

theorem orbitApprox_one {H : ℕ} (h : r ≤ H) {t : ℝ} (ht : 0 ≤ t) :
    orbitApprox ι T (1 : LocalObs (latticeBox d r) q) H t = 1 := by
  rw [orbitApprox_of_le ι _ h, interiorTrajectory, map_one]
  have hp := (system_subsum_ucp hg (bulkInterior d H) (latticeBox d H)
    (fun _ => latticeBox d H) id ht).2.1
  simp only [id_eq] at hp
  rw [hp, map_one]

include hiso hcomp hc

theorem orbitLimit_one (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    orbitLimit ι T (1 : LocalObs (latticeBox d r) q) t = 1 := by
  refine tendsto_nhds_unique_of_eventuallyEq (orbitLimit_tendsto ι hiso hcomp hc _ ht)
    tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop r] with H h
  exact orbitApprox_one ι hg h ht

include hq

theorem orbitLimit_norm (A : LocalObs (latticeBox d r) q) {t : ℝ} (ht : 0 ≤ t) :
    ‖orbitLimit ι T A t‖ ≤ ‖A‖ := by
  refine le_of_tendsto (orbitLimit_tendsto ι hiso hcomp hc A ht).norm ?_
  filter_upwards [eventually_ge_atTop r] with H h
  rw [orbitApprox_of_le ι _ h, hiso]
  exact ((system_subsum_ucp hg (bulkInterior d H) (latticeBox d H)
    (fun _ => latticeBox d H) id ht).2.2 (regionEmbed (latticeBox_mono h) q A)).trans_eq
    (regionEmbed_norm _ hq _)

def localOrbitMap (r : ℕ) {t : ℝ} (ht : 0 ≤ t) : LocalObs (latticeBox d r) q →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun A => orbitLimit ι T A t
      map_add' := fun A B => orbitLimit_add ι hiso hcomp hc A B ht
      map_smul' := fun z A => orbitLimit_smul ι hiso hcomp hc z A ht }
    1 (fun A => by rw [one_mul]; exact orbitLimit_norm ι hiso hcomp hc hg hq A ht)

theorem localOrbitMap_apply (A : LocalObs (latticeBox d r) q) {t : ℝ} (ht : 0 ≤ t) :
    localOrbitMap ι hiso hcomp hc hg hq r ht A = orbitLimit ι T A t := rfl

theorem localOrbitMap_norm (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖localOrbitMap ι hiso hcomp hc hg hq r ht‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
    rw [one_mul]
    exact orbitLimit_norm ι hiso hcomp hc hg hq A ht

end StationaryStates.Common
