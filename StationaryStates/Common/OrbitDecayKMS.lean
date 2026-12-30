import StationaryStates.Common.OrbitDecayCriterion

/-! B Theorem 2.1 reduced to the scale estimate for each actual
sampler. No translation invariance of the initial state is required. -/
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
    (h0 : Φ ∅ = 0) (θ : ℝ) (hθ : 0 < θ)

include hβ hκ hd hq hR hr htr hf hF hgen h0

theorem lindblad_kms_of_decay
    (hdecay : NestedDecay (lindbladSystem q β κ hκ Φ hΦ F) β Φ)
    (ν : QuasiLocal d q →L[ℂ] ℂ) :
    QuasiStationary (lindbladSystem q β κ hκ Φ hΦ F) ν ↔
      DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ν := by
  obtain ⟨_,_,hp,_⟩ := translated_dynamics β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf 0 le_rfl
  have hc := (lindbladSystem_structural q β κ hκ Φ hΦ F).2.2
  have hb := (translated_system_bounds q hq β κ hκ Φ hΦ F hf 0 le_rfl).1
  exact hdecay.kms _ _ _ hΦ hβ.le R hr hR htr h0 hc hb hp
    (lindblad_rate_bound β κ hβ hκ Φ hΦ F hf hF)
    (fun _ => translated_lindblad_iff_denseKMS β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen) ν

include hθ in
theorem clock_kms_of_decay
    (hdecay : NestedDecay (clockSystem q β κ hκ Φ hΦ F θ) β Φ)
    (ν : QuasiLocal d q →L[ℂ] ℂ) :
    QuasiStationary (clockSystem q β κ hκ Φ hΦ F θ) ν ↔
      DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ν := by
  obtain ⟨_,_,_,hp⟩ := translated_dynamics β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ.le
  have hc := (clockSystem_structural q β κ hκ Φ hΦ F θ).2.2
  have hb := (translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ.le).2
  exact hdecay.kms _ _ _ hΦ hβ.le R hr hR htr h0 hc hb hp
    (clock_rate_bound β κ hβ hκ Φ hΦ F hF θ hθ.le)
    (fun _ => translated_clock_iff_denseKMS β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen θ
      hθ h0) ν

end StationaryStates.Common
