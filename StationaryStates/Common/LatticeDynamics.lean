import StationaryStates.Common.InfiniteFormula
import StationaryStates.Common.ThermalShift
import StationaryStates.Common.OrbitModel

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q}
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}

/-- A Proposition 2.4, with the derivative and stationarity tests written
out using the local sampler specified by the integral formulas. -/
def SamplerDynamics (T : FiniteSystem d q)
    (L : (Fin d → ℤ) → QuasiLocal d q → QuasiLocal d q)
    (P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q) : Prop :=
  QuasiDynamics T P ∧
  (∀ (Y : Finset (Fin d → ℤ)) (A : LocalObs Y q),
    let B := regionToAmbient (quasiInclusion d q) Y A
    Summable (fun x => ‖L x B‖) ∧
    HasDerivWithinAt (fun t => P t B) (∑' x, L x B) (Set.Ici 0) 0) ∧
  (∀ ν : QuasiLocal d q →L[ℂ] ℂ,
    (∀ Y A, ν (∑' x, L x (regionToAmbient (quasiInclusion d q) Y A)) = 0) ↔
      ∀ t : ℝ, 0 ≤ t → ∀ B, ν (P t B) = ν B)

theorem dynamics_of_formulas (h : QuasiDynamics T P)
    (L : (Fin d → ℤ) → QuasiLocal d q → QuasiLocal d q)
    (he : ∀ x A, siteLimit (quasiInclusion d q) T x A = L x A) :
    SamplerDynamics T L P := by
  obtain ⟨hgen,hstat⟩ := h.2.2.2.2.2.2.2
  unfold latticeGenerator at hstat
  simp only [he] at hstat
  refine ⟨h, ?_, hstat⟩
  intro Y A B
  obtain ⟨hs,_,hp⟩ := hgen Y A
  unfold latticeGenerator at hp
  simp only [he] at hs hp
  exact ⟨hs,hp⟩

variable {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)

def samplerL (x : Fin d → ℤ) : QuasiLocal d q →L[ℂ] QuasiLocal d q :=
  siteLimit (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) x

include hβ hd hq hR hr htr hf hθ in
theorem stationaryStates_dynamics :
    let I := quasiInclusion d q
    let L := samplerL β κ hκ Φ hΦ F
    let τ := thermalLimit I Φ
    (∀ x A, L x A = flowLindblad β κ τ (ambientSpin F x) A) ∧
    (∀ v A t, latticeShift I v (τ A t) = τ (latticeShift I v A) t) ∧
    ∃ P Q : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q,
      SamplerDynamics (lindbladSystem q β κ hκ Φ hΦ F)
        (fun x => flowLindblad β κ τ (ambientSpin F x)) P ∧
      SamplerDynamics (clockSystem q β κ hκ Φ hΦ F θ)
        (fun x A => NormedSpace.exp (θ • L x) A - A) Q := by
  intro I L τ
  have hL := siteLimit_formula β κ hβ hκ Φ hΦ F hq R hR hr htr hf
  obtain ⟨P,Q,hP,hQ⟩ := translated_dynamics β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ
  exact ⟨hL, thermalLimit_shift Φ hΦ R hr hR htr, P,Q,dynamics_of_formulas hP _ hL,
    dynamics_of_formulas hQ _ (fun x A =>
      DFunLike.congr_fun (translated_clock_limit β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ x) A)⟩

end StationaryStates.Common
