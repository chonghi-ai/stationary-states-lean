import StationaryStates.Common.OrbitState
import StationaryStates.Common.OrbitModulus

/-! The weak-star orbit of a state. Cluster points are defined with filters,
without choosing a sequence or assuming metrizability. -/
open Filter Topology
open scoped ComplexOrder
noncomputable section
namespace StationaryStates.Common

variable {d q : ℕ} [NeZero q]
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ}

def quasiWeakOrbit (P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q)
    (ν : QuasiLocal d q →L[ℂ] ℂ) (t : ℝ) : WeakDual ℂ (QuasiLocal d q) :=
  StrongDual.toWeakDual (ν.comp (P t))

def QuasiCluster (P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q)
    (ν ω : QuasiLocal d q →L[ℂ] ℂ) : Prop :=
  MapClusterPt (StrongDual.toWeakDual ω) atTop (quasiWeakOrbit P ν)

theorem quasiWeak_eval (A : QuasiLocal d q) :
    Continuous (fun ξ : WeakDual ℂ (QuasiLocal d q) => ξ A) :=
  WeakBilin.eval_continuous (topDualPairing ℂ (QuasiLocal d q)) A

theorem QuasiCluster.eval (h : QuasiCluster P ν ω) (A : QuasiLocal d q) {z : ℂ}
    (ht : Tendsto (fun t => ν (P t A)) atTop (𝓝 z)) : ω A = z := by
  let F := map (quasiWeakOrbit P ν) atTop
  haveI : (𝓝 (StrongDual.toWeakDual ω) ⊓ F).NeBot := h
  have he : Tendsto (fun ξ : WeakDual ℂ (QuasiLocal d q) => ξ A) F (𝓝 z) :=
    tendsto_map'_iff.mpr ht
  exact tendsto_nhds_unique (l := 𝓝 (StrongDual.toWeakDual ω) ⊓ F)
    ((quasiWeak_eval A).continuousAt.tendsto.mono_left inf_le_left)
    (he.mono_left inf_le_right)

theorem QuasiCluster.invariant (h : QuasiCluster P ν ω)
    (htr : QuasiTranslation P) (hν : QuasiInvariant ν) : QuasiInvariant ω := by
  intro v B
  refine (isClosed_eq (quasiWeak_eval (latticeShift (quasiInclusion d q) v B))
    (quasiWeak_eval B)).mem_of_mapClusterPt
      (show MapClusterPt _ _ _ from h) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact htr.2 ν hν t ht v B

variable {T : FiniteSystem d q} (hP : QuasiDynamics T P)
include hP

theorem QuasiState.evolve (hν : QuasiState ν) {t : ℝ} (ht : 0 ≤ t) :
    QuasiState (ν.comp (P t)) := by
  letI : PartialOrder (QuasiLocal d q) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (QuasiLocal d q) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨h1,hcp,_⟩ := hP.2.2.2.2.2.1 t ht
  refine ⟨by rw [ContinuousLinearMap.comp_apply, h1, hν.1],fun B => ?_⟩
  have hn : 0 ≤ P t (star B * B) := map_nonneg (ambientCPMap (P t) hcp) (star_mul_self_nonneg B)
  exact map_nonneg hν.toPositive hn

theorem QuasiCluster.state (h : QuasiCluster P ν ω) (hν : QuasiState ν) : QuasiState ω := by
  constructor
  · apply h.eval 1
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht =>
      (QuasiState.evolve hP hν ht).1.symm)
  · intro B
    exact (isClosed_le (continuous_const (y := (0 : ℂ))) (quasiWeak_eval (star B * B))).mem_of_mapClusterPt
      (show MapClusterPt _ _ _ from h) ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht =>
        (QuasiState.evolve hP hν ht).2 B)

end StationaryStates.Common
