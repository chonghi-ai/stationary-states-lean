import StationaryStates.Common.OrbitCesaroKMS
import StationaryStates.Common.KmsEntireDense
import StationaryStates.Common.BalanceLowDimension

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F)

    (hF : ∀ x a, (F x a).IsHermitian)
    (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤)
    (h0 : Φ ∅ = 0) (θ : ℝ) (hθ : 0 < θ)

def CesaroConclusion (T : FiniteSystem d q) (β : ℝ)
    (τ : QuasiLocal d q → ℝ → QuasiLocal d q) : Prop :=
  ∀ (P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q) (hp : QuasiDynamics T P),
    (∃! ω, EntireKMS β τ ω) →
    ∃ ω, EntireKMS β τ ω ∧ QuasiStationary T ω ∧
      (∀ μ, QuasiStationary T μ → μ = ω) ∧
      ∀ ν (hν : QuasiState ν),
        Tendsto (quasiCesaroWeak hp hν) atTop (𝓝 (StrongDual.toWeakDual ω)) ∧
          ∀ A, Tendsto (fun u : ℝ => u⁻¹ • (∫ t in (0 : ℝ)..u, ν (P t A))) atTop (𝓝 (ω A))

theorem cesaroConclusion_of_stationary {T : FiniteSystem d q}
    {τ : QuasiLocal d q → ℝ → QuasiLocal d q} (hτ : ThermalAction τ)
    (hk : ∀ ν, QuasiStationary T ν ↔ DenseKMS β τ ν) : CesaroConclusion T β τ := by
  rintro P hp ⟨ω,hw,hu⟩
  have hv : ∃! ω, DenseKMS β τ ω := ⟨ω,(denseKMS_iff_entireKMS hτ).mpr hw,
    fun _ h => hu _ ((denseKMS_iff_entireKMS hτ).mp h)⟩
  obtain ⟨ρ,hr',hs⟩ := quasi_cesaro_kms hp hk hv
  exact ⟨ρ,(denseKMS_iff_entireKMS hτ).mp hr',hs⟩

include hβ hd hq hR hr htr hf hF h0 hθ hgen

theorem theoremB21 (hcase : d = 1 ∨ (d = 2 ∧ InteractionCommutes Φ)) (ν : QuasiLocal d q →L[ℂ] ℂ) :
    (QuasiStationary (lindbladSystem q β κ hκ Φ hΦ F) ν ↔ EntireKMS β (thermalLimit (quasiInclusion d q) Φ) ν) ∧
    (QuasiStationary (clockSystem q β κ hκ Φ hΦ F θ) ν ↔ EntireKMS β (thermalLimit (quasiInclusion d q) Φ) ν) := by
  obtain ⟨h₁,h₂⟩ := lowDimensional_stationary β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen h0 θ hθ hcase ν
  have hτ := thermalAction_lattice Φ hΦ hq R hr hR htr
  exact ⟨h₁.trans (denseKMS_iff_entireKMS hτ),h₂.trans (denseKMS_iff_entireKMS hτ)⟩

theorem corollaryB22 (hcase : d = 1 ∨ (d = 2 ∧ InteractionCommutes Φ)) :
    CesaroConclusion (lindbladSystem q β κ hκ Φ hΦ F) β (thermalLimit (quasiInclusion d q) Φ) ∧ CesaroConclusion (clockSystem q β κ hκ Φ hΦ F θ) β (thermalLimit (quasiInclusion d q) Φ) := by
  have h := lowDimensional_stationary β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen h0 θ hθ hcase
  have hτ := thermalAction_lattice Φ hΦ hq R hr hR htr
  exact ⟨cesaroConclusion_of_stationary β hτ (fun ν => (h ν).1),
    cesaroConclusion_of_stationary β hτ (fun ν => (h ν).2)⟩

end StationaryStates.Common
