import StationaryStates.Common.OrbitBoundaryDistance
import StationaryStates.Common.InfiniteFormula

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)

/- A Lemma 3.2, with the true distance to the complement and the two clock
updates viewed as maps of the quasi-local algebra. -/
include hβ hd hq hR hr htr hf hθ in
theorem lemmaA32 :
    let ι := quasiInclusion d q
    let T := lindbladSystem q β κ hκ Φ hΦ F
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ D : Finset (Fin d → ℤ), ∀ x ∈ D,
        let ℓ := Metric.infDist x (D : Set (Fin d → ℤ))ᶜ
        let ε := C * (1 + ℓ)^d * Real.exp (-c * ℓ)
        let L := siteLimit ι T x
        let L' := quasiSite ι T D x
        ‖L - L'‖ ≤ ε ∧ ‖NormedSpace.exp (θ • L) - NormedSpace.exp (θ • L')‖ ≤ θ * ε := by
  intro ι T
  obtain ⟨C,c,hC,hc,hL,hE⟩ := translated_boundary β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ
  refine ⟨C,c,hC,hc,fun D x hx => ?_⟩
  obtain ⟨i,hi,hℓ,hsep⟩ := lattice_infDist_compl hd hx
  dsimp only
  rw [hℓ]
  have he := hE.2.2 D x hx i hi hsep
  rw [translated_clock_limit β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ x,
    translated_clock_finite β κ hκ Φ hΦ F hq hf θ hθ D x hx,sub_sub_sub_cancel_right] at he
  exact ⟨hL.2.2 D x hx i hi hsep,he⟩

end StationaryStates.Common
end
