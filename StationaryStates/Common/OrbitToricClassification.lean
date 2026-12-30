import StationaryStates.Common.OrbitToricTemperature
import StationaryStates.Common.BalanceClassification

/-! B Corollary 2.4. The classification of stationary states requires
no external uniqueness theorem. The only external input used for
uniqueness is the at-most-one part of AFH/PP at inverse temperature 2β
for the projector Hamiltonian. Existence follows from finite Gibbs boxes. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology

def ToricPPUnique (s : ℝ) : Prop :=
  ∀ μ ν : QuasiLocal 2 4 →L[ℂ] ℂ,
    EntireKMS s (thermalLimit (quasiInclusion 2 4) toricProjector) μ →
    EntireKMS s (thermalLimit (quasiInclusion 2 4) toricProjector) ν → μ = ν

theorem toricUnique (β : ℝ) (hβ : 0 < β) (hPP : ToricPPUnique (2*β)) :
    ∃! ω, EntireKMS β (thermalLimit (quasiInclusion 2 4) toricInteraction) ω := by
  obtain ⟨ω,_,_,hw,_⟩ := faithful_kms_exists β hβ.le toricInteraction
    toricInteraction_hermitian 1 toricInteraction_range le_rfl toricInteraction_translate
  exact ⟨ω,hw,fun μ hm => hPP μ ω ((toric_temperature β μ).mp hm) ((toric_temperature β ω).mp hw)⟩

def ToricSamplerConclusion (T : FiniteSystem 2 4) (ω : QuasiLocal 2 4 →L[ℂ] ℂ) : Prop :=
  (∀ μ, QuasiStationary T μ ↔ μ = ω) ∧ (∃ P, QuasiDynamics T P) ∧
    ∀ P (hp : QuasiDynamics T P) ν (hν : QuasiState ν),
      Tendsto (quasiCesaroWeak hp hν) atTop (𝓝 (StrongDual.toWeakDual ω)) ∧
        ∀ A, Tendsto (fun u : ℝ => u⁻¹ • (∫ t in (0 : ℝ)..u, ν (P t A))) atTop (𝓝 (ω A))

theorem toricSamplerConclusion_of_cesaro {T : FiniteSystem 2 4} {β : ℝ}
    {ω : QuasiLocal 2 4 →L[ℂ] ℂ}
    (hw : EntireKMS β (thermalLimit (quasiInclusion 2 4) toricInteraction) ω)
    (hu : ∀ μ, EntireKMS β (thermalLimit (quasiInclusion 2 4) toricInteraction) μ → μ = ω)
    (he : ∀ μ, QuasiStationary T μ ↔
      EntireKMS β (thermalLimit (quasiInclusion 2 4) toricInteraction) μ)
    (hp : ∃ P, QuasiDynamics T P)
    (hc : CesaroConclusion T β (thermalLimit (quasiInclusion 2 4) toricInteraction)) :
    ToricSamplerConclusion T ω := by
  refine ⟨fun μ => (he μ).trans ⟨hu μ,fun h => h.symm ▸ hw⟩,hp,?_⟩
  intro P hd
  obtain ⟨ν,hν,_,_,h⟩ := hc P hd ⟨ω,hw,hu⟩
  exact hu ν hν ▸ h

variable {α : Type} [Fintype α] (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (F : (x : ToricSite) → α → LocalObs {x} 4)
    (hf : SiteTranslates F) (hF : ∀ x a, (F x a).IsHermitian)
    (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤)
    (θ : ℝ) (hθ : 0 < θ)

include hβ hf hF hgen hθ

theorem toric_classification (ν : QuasiLocal 2 4 →L[ℂ] ℂ) :
    let τ := thermalLimit (quasiInclusion 2 4) toricInteraction
    (QuasiStationary (lindbladSystem 4 β κ hκ toricInteraction toricInteraction_hermitian F) ν ↔
      EntireKMS β τ ν) ∧
    (QuasiStationary (clockSystem 4 β κ hκ toricInteraction toricInteraction_hermitian F θ) ν ↔
      EntireKMS β τ ν) :=
  theoremB21 β κ hβ hκ toricInteraction toricInteraction_hermitian F
    (by decide) (by decide) 1 le_rfl toricInteraction_range toricInteraction_translate
    hf hF hgen toricInteraction_empty θ hθ (Or.inr ⟨rfl,toricInteraction_commutes⟩) ν

theorem corollaryB24 (hPP : ToricPPUnique (2*β)) :
    let τ := thermalLimit (quasiInclusion 2 4) toricInteraction
    ∃ ω, (∀ μ, EntireKMS β τ μ ↔ μ = ω) ∧
      ToricSamplerConclusion (lindbladSystem 4 β κ hκ toricInteraction toricInteraction_hermitian F) ω ∧
      ToricSamplerConclusion (clockSystem 4 β κ hκ toricInteraction toricInteraction_hermitian F θ) ω := by
  obtain ⟨ω,hw,hu⟩ := toricUnique β hβ hPP
  obtain ⟨P,Q,hp,hq⟩ := translated_dynamics β κ hβ hκ toricInteraction
    toricInteraction_hermitian F (by decide) (by decide) 1 le_rfl toricInteraction_range
    toricInteraction_translate hf θ hθ.le
  obtain ⟨hl,hc⟩ := corollaryB22 β κ hβ hκ toricInteraction toricInteraction_hermitian F
    (by decide) (by decide) 1 le_rfl toricInteraction_range toricInteraction_translate
    hf hF hgen toricInteraction_empty θ hθ (Or.inr ⟨rfl,toricInteraction_commutes⟩)
  have he := toric_classification β κ hβ hκ F hf hF hgen θ hθ
  exact ⟨ω,fun μ => ⟨hu μ,fun h => h.symm ▸ hw⟩,
    toricSamplerConclusion_of_cesaro hw hu (fun μ => (he μ).1) ⟨P,hp⟩ hl,
    toricSamplerConclusion_of_cesaro hw hu (fun μ => (he μ).2) ⟨Q,hq⟩ hc⟩

end StationaryStates.Common
