import StationaryStates.Common.OrbitCesaroGenerator

/-! Every weak-star accumulation point of a single state's Cesàro
means is a stationary state. Compactness does not use translation symmetry. -/
open Filter Topology MeasureTheory
noncomputable section
namespace StationaryStates.Common
open scoped ComplexOrder Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q}
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q} (hp : QuasiDynamics T P)
    {ν : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiState ν)

def quasiCesaroWeak (u : ℝ) : WeakDual ℂ (QuasiLocal d q) :=
  StrongDual.toWeakDual (quasiCesaro hp hν u)

theorem quasiCesaro_bounded :
    ∀ᶠ t in atTop, quasiCesaroWeak hp hν t ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (QuasiLocal d q)) 1 := by
  filter_upwards with t
  rw [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right]
  exact (quasiCesaro_state hp hν t).norm_le_one

theorem quasiCesaro_cluster {ξ : WeakDual ℂ (QuasiLocal d q)}
    (h : MapClusterPt ξ atTop (quasiCesaroWeak hp hν)) :
    QuasiStationary T (WeakDual.toStrongDual ξ) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (isClosed_eq (quasiWeak_eval 1) (continuous_const (y := (1 : ℂ)))).mem_of_mapClusterPt
      h (Eventually.of_forall fun t => (quasiCesaro_state hp hν t).1)
  · intro A
    exact (isClosed_le (continuous_const (y := (0 : ℂ))) (quasiWeak_eval (star A * A))).mem_of_mapClusterPt
      h (Eventually.of_forall fun t => (quasiCesaro_state hp hν t).2 A)
  · intro Y A
    let B := latticeGenerator (quasiInclusion d q) T (regionToAmbient (quasiInclusion d q) Y A)
    let F := map (quasiCesaroWeak hp hν) atTop
    haveI : (𝓝 ξ ⊓ F).NeBot := h
    have he : Tendsto (fun w : WeakDual ℂ (QuasiLocal d q) => w B) F (𝓝 0) :=
      tendsto_map'_iff.mpr (quasiCesaro_generator_tendsto hp hν Y A)
    exact tendsto_nhds_unique (l := 𝓝 ξ ⊓ F)
      ((quasiWeak_eval B).continuousAt.tendsto.mono_left inf_le_left) (he.mono_left inf_le_right)

theorem quasiCesaro_has_stationary :
    ∃ ω, QuasiStationary T ω ∧
      MapClusterPt (StrongDual.toWeakDual ω) atTop (quasiCesaroWeak hp hν) := by
  obtain ⟨ξ,_,hξ⟩ := (WeakDual.isCompact_closedBall ℂ
    (0 : StrongDual ℂ (QuasiLocal d q)) 1).exists_mapClusterPt_of_frequently
      (quasiCesaro_bounded hp hν).frequently
  exact ⟨WeakDual.toStrongDual ξ,quasiCesaro_cluster hp hν hξ,hξ⟩

theorem quasiCesaro_limit {ω : QuasiLocal d q →L[ℂ] ℂ}
    (hu : ∀ ξ, QuasiStationary T ξ → ξ = ω) :
    Tendsto (quasiCesaroWeak hp hν) atTop (𝓝 (StrongDual.toWeakDual ω)) := by
  refine (WeakDual.isCompact_closedBall ℂ
    (0 : StrongDual ℂ (QuasiLocal d q)) 1).tendsto_nhds_of_unique_mapClusterPt
      (quasiCesaro_bounded hp hν) ?_
  intro ξ _ hξ
  exact congrArg StrongDual.toWeakDual (hu _ (quasiCesaro_cluster hp hν hξ))

end StationaryStates.Common
