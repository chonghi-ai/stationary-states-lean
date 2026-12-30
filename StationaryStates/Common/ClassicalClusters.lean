import StationaryStates.Common.ClassicalGdelta
import StationaryStates.Common.OrbitGlobalKMS
import StationaryStates.Common.IsingGenerate
import StationaryStates.Common.ClassicalContinuity

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ν ω : QuasiLocal 2 2 →L[ℂ] ℂ} {p : DlrLaw}
    {P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2}

def spinTwoPhases (P : ℝ → QuasiLocal 2 2 →L[ℂ] QuasiLocal 2 2) (p q : DlrLaw) :
    Set TIClassical :=
  {m | MapClusterPt p atTop (spinLaw P m) ∧ MapClusterPt q atTop (spinLaw P m)}

theorem spinTwoPhases_gdelta (p q : DlrLaw) : IsGδ (spinTwoPhases P p q) :=
  (phase_cluster_gdelta (spinLaw P) (fun t => spinLaw_continuous t) p).inter
    (phase_cluster_gdelta (spinLaw P) (fun t => spinLaw_continuous t) q)

variable (β κ J : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (hp : QuasiDynamics (lindbladSystem 2 β κ hκ (isingInteraction J) (isingInteraction_hermitian J) isingCouplings) P) (ht : QuasiTranslation P)

include hp hβ ht in
theorem ising_lift_clusters (m : TIClassical) :
    (∃ ω, QuasiCluster P (classicalLift m) ω) ∧
    ∀ ω, QuasiCluster P (classicalLift m) ω →
      QuasiInvariant ω ∧ EntireKMS β (thermalLimit (quasiInclusion 2 2) (isingInteraction J)) ω := by
  have ha := translated_lindblad_attraction β κ hβ hκ (isingInteraction J)
    (isingInteraction_hermitian J) isingCouplings (by decide) (by decide) 1 le_rfl
    (isingInteraction_range J) (isingInteraction_translates J) isingCouplings_translates
    isingCouplings_hermitian hp ht isingCouplings_generate
  have hτ := thermalAction_lattice _ (isingInteraction_hermitian J) (by decide) 1
    (isingInteraction_range J) le_rfl (isingInteraction_translates J)
  obtain ⟨h₁,h₂⟩ := ha.cluster (classicalLift_state m) (classicalLift_invariant m)
  exact ⟨h₁,fun ω hw => ⟨(h₂ ω hw).1,(denseKMS_iff_entireKMS hτ).mp (h₂ ω hw).2⟩⟩

include hp hβ ht in
theorem ising_two_limits {q : DlrLaw} (hsep : p ≠ q)
    (hks : Dense (spinTwoPhases P p q)) :
    ∃ G : Set TIClassical, Dense G ∧ IsGδ G ∧
      ∀ m ∈ G, QuasiInvariant (classicalLift m) ∧
        MapClusterPt p atTop (spinLaw P m) ∧ MapClusterPt q atTop (spinLaw P m) ∧
        (¬ ∃ ξ, Tendsto (quasiWeakOrbit P (classicalLift m)) atTop (𝓝 ξ)) ∧
        (∃ ω, QuasiCluster P (classicalLift m) ω) ∧
        ∀ ω, QuasiCluster P (classicalLift m) ω →
          QuasiInvariant ω ∧ EntireKMS β (thermalLimit (quasiInclusion 2 2) (isingInteraction J)) ω :=
  ⟨_,hks,spinTwoPhases_gdelta _ _,fun m hm =>
    ⟨classicalLift_invariant m,hm.1,hm.2,phase_nonconvergence hsep hm.1 hm.2,
      ising_lift_clusters β κ J hβ hκ hp ht m⟩⟩

end StationaryStates.Common
