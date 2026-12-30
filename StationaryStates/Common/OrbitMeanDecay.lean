import StationaryStates.Common.BalanceBoxes
import StationaryStates.Common.OrbitDecayKMS
import StationaryStates.Common.OrbitBulkTranslations

/-! A Proposition 7.5. The mean-entropy bound is required uniformly
over the regularized stationary states. Translations preserve stationarity. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q} {β : ℝ}
    {Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ}
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (hp : QuasiDynamics T P) (ht : QuasiTranslation P)
    (hc : SystemCompatible T) {M : ℝ} (hb : SystemBound T M) (hcov : SystemShift T)

def MeanDecay (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) : Prop :=
  ∃ L : ℕ → ℕ, ∃ Θ : ℕ → ℝ,
    Tendsto (fun i => Θ i / (latticeBox d i).card) atTop (𝓝 0) ∧
    ∀ (μ : QuasiLocal d q →L[ℂ] ℂ) (hμ : QuasiState μ), QuasiStationary T μ →
      EntropySize β Φ hμ (gibbsVolumeRate q β (originInteractionNorm Φ) + 1) →
      ∀ i, boxJ T β Φ hμ i (i + L i) ≤ Θ i

theorem QuasiState.shifted (hn : QuasiState ν) (z : Fin d → ℤ) :
    QuasiState (ν.comp (latticeShift (quasiInclusion d q) z)) := by
  constructor
  · rw [ContinuousLinearMap.comp_apply, latticeShift_one _ quasiInclusion_norm
      quasiInclusion_comp (quasiInclusion_dense d q),hn.1]
  · intro A
    rw [ContinuousLinearMap.comp_apply,latticeShift_mul (quasiInclusion d q) quasiInclusion_norm
      quasiInclusion_comp (quasiInclusion_dense d q) z (star A) A,latticeShift_star (quasiInclusion d q) quasiInclusion_norm
      quasiInclusion_comp (quasiInclusion_dense d q) z A]
    exact hn.2 _

include hp ht in
theorem QuasiStationary.shifted (hn : QuasiStationary T ν) (z : Fin d → ℤ) :
    QuasiStationary T (ν.comp (latticeShift (quasiInclusion d q) z)) := by
  have hf := hp.2.2.2.2.2.2.2.2
  refine ⟨hn.1.shifted z,(hf _).mpr fun s hs A => ?_⟩
  rw [ContinuousLinearMap.comp_apply,← ht.1 z s hs,(hf ν).mp hn.2 s hs]
  rfl

include hp hc hb hcov in
theorem QuasiDynamics.site_shift (v x : Fin d → ℤ) (A : QuasiLocal d q) :
    let ι := quasiInclusion d q
    latticeShift ι v (siteLimit ι T x A) =
      siteLimit ι T (x+v) (latticeShift ι v A) := by
  intro ι
  have hu (x : Fin d → ℤ) (A : QuasiLocal d q) :
      Tendsto (fun D => quasiSite ι T D x A) atTop (𝓝 (siteLimit ι T x A)) :=
    ((ContinuousLinearMap.apply ℂ (QuasiLocal d q) A).continuous.tendsto _).comp
      (hp.2.2.2.2.2.2.1 x)
  have ha := ((latticeShift ι v).continuous.tendsto _).comp (hu x A)
  have hb' := (hu (x+v) (latticeShift ι v A)).comp (shiftRegion_cofinal v)
  refine tendsto_nhds_unique ha (hb'.congr' ?_)
  filter_upwards [eventually_ge_atTop ({x} : Finset (Fin d → ℤ))] with D hD
  exact (quasiSite_shift ι quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
    T hc hb hcov v (show x ∈ D from hD (Finset.mem_singleton_self _)) A).symm

end StationaryStates.Common
