import StationaryStates.Common.OrbitDensityKMS
import StationaryStates.Common.BalanceMean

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

include hβ hd hq hR hr htr hf hF h0 hθ hgen in
theorem propositionA75 (ν : QuasiLocal d q →L[ℂ] ℂ)
    (h : QuasiStationary (lindbladSystem q β κ hκ Φ hΦ F) ν ∨ QuasiStationary (clockSystem q β κ hκ Φ hΦ F θ) ν) :
    KMSInDensity β (thermalLimit (quasiInclusion d q) Φ) ν := by
  have hm := translated_meanDecay β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF h0 θ hθ
  exact h.elim (lindblad_density_of_mean β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen h0 hm.1)
    (clock_density_of_mean β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen h0 θ hθ hm.2)

end StationaryStates.Common
