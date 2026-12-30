import StationaryStates.Common.OrbitSpinOrbit
import StationaryStates.Common.ClassicalKS

/-! The two-phase nonconvergence statement on the space of
translation-invariant Borel probability measures with its weak topology.
The KS input, when needed to establish the premise, stays explicit. -/
open MeasureTheory Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ENNReal

variable {β J : ℝ} {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2}
    {plus minus : DlrLaw} {T : FiniteSystem 2 2} (hp : QuasiDynamics T P)

def SpinMeasureNonconvergence (β J : ℝ) (hp : QuasiDynamics T P)
    (plus minus : DlrLaw) : Prop :=
  ∃ p q : SpinMeasure, measureLaw p = plus ∧ measureLaw q = minus ∧
    IsingDLR β J (measureLaw p) ∧ IsingDLR β J (measureLaw q) ∧ p ≠ q ∧
    ∃ G : Set TISpinMeasure, Dense G ∧ IsGδ G ∧
      ∀ μ ∈ G, QuasiState (spinIntegral μ.val) ∧ QuasiInvariant (spinIntegral μ.val) ∧
        MapClusterPt p atTop (spinMeasureOrbit hp μ) ∧
        MapClusterPt q atTop (spinMeasureOrbit hp μ) ∧
        (¬ ∃ ξ, Tendsto (spinMeasureOrbit hp μ) atTop (𝓝 ξ)) ∧
        (¬ ∃ ξ, Tendsto (quasiWeakOrbit P (spinIntegral μ.val)) atTop (𝓝 ξ)) ∧
        (∃ ω, QuasiCluster P (spinIntegral μ.val) ω) ∧
        ∀ ω, QuasiCluster P (spinIntegral μ.val) ω →
          QuasiInvariant ω ∧ EntireKMS β (thermalLimit (quasiInclusion 2 2) (isingInteraction J)) ω

theorem IsingNonconvergence.measures (h : IsingNonconvergence β J P plus minus) :
    SpinMeasureNonconvergence β J hp plus minus := by
  obtain ⟨hp₀,hq₀,hp₁,hq₁,hsep,G,hG,hδ,ha⟩ := h
  obtain ⟨p,hp'⟩ := measureLaw_exists hp₀
  obtain ⟨q,hq'⟩ := measureLaw_exists hq₀
  have hne : p ≠ q := fun he => hsep (hp'.symm.trans ((congrArg measureLaw he).trans hq'))
  refine ⟨p,q,hp',hq',hp'.symm ▸ hp₁,hq'.symm ▸ hq₁,hne,tiSpinHomeomorph ⁻¹' G,
    hG.preimage tiSpinHomeomorph.isOpenMap,isGδ_induced tiSpinHomeomorph.continuous hδ,?_⟩
  intro μ hμ
  obtain ⟨hi,ha₁,ha₂,hn,hex,hk⟩ := ha (tiSpinHomeomorph μ) hμ
  have h₁ := (spinMeasureOrbit_cluster_iff hp μ p).mpr (by rw [hp']; exact ha₁)
  have h₂ := (spinMeasureOrbit_cluster_iff hp μ q).mpr (by rw [hq']; exact ha₂)
  rw [classicalLift_spinIntegral] at hi hn hex hk
  exact ⟨spinIntegral_state μ.val,hi,h₁,h₂,
    spinMeasureOrbit_nonconvergent hp μ hne h₁ h₂,hn,hex,hk⟩

end StationaryStates.Common
