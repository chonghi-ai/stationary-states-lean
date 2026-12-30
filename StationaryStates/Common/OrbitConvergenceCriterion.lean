import StationaryStates.Common.OrbitCharacterization

/-! A Corollary 2.6(ii). First identify the candidate common limit,
then formulate the equivalence with unique existence. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {β : ℝ} {τ : QuasiLocal d q → ℝ → QuasiLocal d q}
    {T : FiniteSystem d q} {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {ν : QuasiLocal d q →L[ℂ] ℂ} (h : KMSAttraction β τ T P)

include h

theorem KMSAttraction.convergence (ω : QuasiLocal d q →L[ℂ] ℂ) :
    (∀ ν, QuasiState ν → QuasiInvariant ν →
      Tendsto (quasiWeakOrbit P ν) atTop (𝓝 (StrongDual.toWeakDual ω))) ↔
    (QuasiInvariant ω ∧ DenseKMS β τ ω) ∧ ∀ ρ, QuasiInvariant ρ ∧ DenseKMS β τ ρ → ρ = ω := by
  constructor
  · intro hc
    obtain ⟨ν,hn,hi⟩ := quasiState_invariant_exists d q
    refine ⟨h.2.2 ν hn hi ω (hc ν hn hi).mapClusterPt,fun ρ hρ => ?_⟩
    have hf := (h.2.1 ρ hρ.2).fixed h.1
    ext A
    have hl : Tendsto (fun t => ρ (P t A)) atTop (𝓝 (ω A)) :=
      (quasiWeak_eval A).continuousAt.tendsto.comp (hc ρ hρ.2.1 hρ.1)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hf t ht A).symm)) hl
  · rintro ⟨_,hu⟩ ν hn hi
    exact quasiWeakOrbit_limit h.1 fun ρ hρ => hu ρ (h.2.2 ν hn hi ρ hρ)

theorem KMSAttraction.unique_iff :
    (∃! ω, QuasiInvariant ω ∧ DenseKMS β τ ω) ↔
    ∃ ω, QuasiState ω ∧ ∀ ν, QuasiState ν → QuasiInvariant ν →
      Tendsto (quasiWeakOrbit P ν) atTop (𝓝 (StrongDual.toWeakDual ω)) := by
  constructor
  · rintro ⟨ω,hw,hu⟩
    exact ⟨ω,hw.2.1,(h.convergence ω).mpr ⟨hw,hu⟩⟩
  · rintro ⟨ω,_,hc⟩
    exact ⟨ω,(h.convergence ω).mp hc⟩

end StationaryStates.Common
