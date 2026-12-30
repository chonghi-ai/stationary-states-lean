import StationaryStates.Common.OrbitConvergenceCriterion

/-! A Theorems 2.2 and 2.5, Corollaries 2.3 and 2.6, for the concrete
completion. Stationarity is on the local algebra, with no translation
assumption on the observable. Both flows have the same common limit
whenever one of them converges from every invariant state. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F)

    (hF : ∀ x a, (F x a).IsHermitian)
    (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤)
    (θ : ℝ) (hθ : 0 < θ) (h0 : Φ ∅ = 0)
    {ν : QuasiLocal d q →L[ℂ] ℂ}

include hβ hκ hF hd hq hR hr htr hf hgen hθ h0

set_option maxHeartbeats 800000 in
theorem translated_attraction :
    let L := lindbladSystem q β κ hκ Φ hΦ F
    let C := clockSystem q β κ hκ Φ hΦ F θ
    let τ := thermalLimit (quasiInclusion d q) Φ
    ∃ P Q, (KMSAttraction β τ L P ∧ QuasiUnique L P ∧ QuasiTranslation P) ∧
      (KMSAttraction β τ C Q ∧ QuasiUnique C Q ∧ QuasiTranslation Q) ∧
      (∃ ω, QuasiInvariant ω ∧ DenseKMS β τ ω) ∧
      (∀ ω, (∀ ν, QuasiState ν → QuasiInvariant ν →
          Tendsto (quasiWeakOrbit P ν) atTop (𝓝 (StrongDual.toWeakDual ω))) ↔
        ∀ ν, QuasiState ν → QuasiInvariant ν →
          Tendsto (quasiWeakOrbit Q ν) atTop (𝓝 (StrongDual.toWeakDual ω))) := by
  intro L C τ
  obtain ⟨P,Q,hp,hw⟩ := translated_dynamics_unique β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ.le
  have hL := translated_lindblad_attraction β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF
    hp.1 hp.2.2 hgen
  have hC := translated_clock_attraction β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF
    θ hw.1 hw.2.2 hgen hθ h0
  exact ⟨P,Q,⟨hL,hp.2⟩,⟨hC,hw.2⟩,hL.exists,
    fun ω => (hL.convergence ω).trans (hC.convergence ω).symm⟩

theorem translated_stationary_iff_denseKMS (hn : QuasiState ν) (hi : QuasiInvariant ν) :
    let ι := quasiInclusion d q
    let stationary := fun T : FiniteSystem d q =>
      ∀ Y A, ν (latticeGenerator ι T (regionToAmbient ι Y A)) = 0
    let kms := DenseKMS β (thermalLimit ι Φ) ν
    (stationary (lindbladSystem q β κ hκ Φ hΦ F) ↔ kms) ∧
      (stationary (clockSystem q β κ hκ Φ hΦ F θ) ↔ kms) := by
  obtain ⟨_,_,hL,hC,_⟩ := translated_attraction β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen
    θ hθ h0
  exact ⟨hL.1.stationary_iff hn hi,hC.1.stationary_iff hn hi⟩

end StationaryStates.Common
