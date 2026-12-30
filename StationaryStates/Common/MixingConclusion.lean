import StationaryStates.Common.OrbitClockTests
import StationaryStates.Common.KmsEntireEquiv
import StationaryStates.Common.OrbitGaussianKMS
import StationaryStates.Common.MixingRate

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q}
    {γ : BoxEquilibrium d q} {W : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ}

def QuasiStationary (T : FiniteSystem d q) (ω : QuasiLocal d q →L[ℂ] ℂ) : Prop :=
  QuasiState ω ∧ ∀ X A, ω (latticeGenerator (quasiInclusion d q) T (regionToAmbient (quasiInclusion d q) X A)) = 0

def QuasiEquilibrium (T : FiniteSystem d q)
    (W : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q)
    (γ : BoxEquilibrium d q) (β : ℝ) (τ : QuasiLocal d q → ℝ → QuasiLocal d q)
    (ω : QuasiLocal d q →L[ℂ] ℂ) : Prop :=
  QuasiStationary T ω ∧ EntireKMS β τ ω ∧ QuasiConverges W ω ∧
  (∀ ν, QuasiState ν → Tendsto (quasiWeakOrbit W ν) atTop (𝓝 (StrongDual.toWeakDual ω))) ∧
  (∀ ν, QuasiStationary T ν → ν = ω) ∧ (∀ ν, EntireKMS β τ ν → ν = ω) ∧
  BoxGibbsConvergence γ ω

theorem QuasiConverges.weak (h : QuasiConverges W ω) (hp : QuasiDynamics T W)
    (hν : QuasiState ν) :
    Tendsto (quasiWeakOrbit W ν) atTop (𝓝 (StrongDual.toWeakDual ω)) := by
  apply quasiWeakOrbit_limit hp
  intro ρ hρ
  ext B
  exact hρ.eval B (h.eval hν.1 B)

theorem QuasiConverges.unique_stationary (h : QuasiConverges W ω)
    (hp : QuasiDynamics T W) (hν : QuasiStationary T ν) : ν = ω :=
  h.unique hν.1.1 ((hp.2.2.2.2.2.2.2.2 ν).mp hν.2)

theorem MixingApproximation.equilibrium (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hq : 1 ≤ q) (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R)
    (htr : InteractionTranslates Φ)
    (hs : ∀ ν, GaussianKMS β (thermalLimit (quasiInclusion d q) Φ) ν → QuasiSiteStationary T ν)
    (hp : QuasiDynamics T W) (ha : MixingApproximation W (gibbsBoxes β Φ hΦ)) :
    ∃ ω, QuasiEquilibrium T W (gibbsBoxes β Φ hΦ) β (thermalLimit (quasiInclusion d q) Φ) ω := by
  obtain ⟨ω,hω,hc,hb⟩ := ha.converges hp
  have ht := thermalAction_lattice Φ hΦ hq R hr hR htr
  have hk := (hb.gaussianKMS β Φ hΦ hq R hr hR htr).entire ht
  exact ⟨ω,⟨hω,(hp.2.2.2.2.2.2.2.2 ω).mpr (hc.invariant hp)⟩,hk,hc,fun _ => hc.weak hp,
    fun _ => hc.unique_stationary hp,fun ν hn =>
      hc.unique hn.1.1 ((hs ν (hn.gaussian ht)).fixed hp),hb⟩

end StationaryStates.Common
