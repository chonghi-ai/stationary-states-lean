import StationaryStates.Common.ThermalIntegral
import StationaryStates.Common.MixingState

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q] {β : ℝ} {τ : QuasiLocal d q → ℝ → QuasiLocal d q}
    {ω : QuasiLocal d q →L[ℂ] ℂ}

def gibbsBoxes (β : ℝ) (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    (hΦ : ∀ Z, (Φ Z).IsHermitian) : BoxEquilibrium d q :=
  fun N => boxGibbs β (boxHamiltonian (latticeBox d N) q Φ)
    (boxHamiltonian_hermitian (latticeBox d N) q Φ hΦ)

def GaussianKMS (β : ℝ) (τ : QuasiLocal d q → ℝ → QuasiLocal d q)
    (ω : QuasiLocal d q →L[ℂ] ℂ) : Prop :=
  QuasiState ω ∧ ∀ κ : ℝ, 0 < κ → ∀ A B,
    ω (A * flowFilter τ (fKernel (4*β) κ) B) = ω (flowFilter τ (fKernel 0 κ) B * A)

def ThermalAction {E : Type} [CStarAlgebra E] (τ : E → ℝ → E) : Prop :=
  (∀ A t, ‖τ A t‖ = ‖A‖) ∧ (∀ A, Continuous (τ A)) ∧ (∀ A, τ A 0 = A) ∧
  (∀ A t s, τ A (t+s) = τ (τ A s) t) ∧ (∀ t, ∃ U : E ≃⋆ₐ[ℂ] E, ∀ A, U A = τ A t)

theorem thermalAction_lattice (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    (hΦ : ∀ Z, (Φ Z).IsHermitian) (hq : 1 ≤ q) (R : ℕ) (hr : InteractionRange Φ R)
    (hR : 1 ≤ R) (htr : InteractionTranslates Φ) :
    ThermalAction (thermalLimit (quasiInclusion d q) Φ) := by
  obtain ⟨S,hs,ht⟩ := exists_siteStrength_translate Φ hr htr.norm_eq
  exact ⟨thermal_norm (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht,
    thermal_continuous (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht,
    thermal_zero (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht,
    thermal_group (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht,
    fun t => ⟨thermalAutomorphism (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) Φ hΦ hq R hr hR S hs ht t, fun _ => rfl⟩⟩

theorem GaussianKMS.normalized (h : GaussianKMS β τ ω) : ω 1 = 1 := h.1.1

end StationaryStates.Common
