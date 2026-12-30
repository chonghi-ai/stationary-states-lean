import StationaryStates.Common.CommuteSite
import StationaryStates.Common.CutoffProfile

/-! The common exact finite-range profile in B, Lemma 3.3(a). -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {α : Type} [Fintype α]
    (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)

theorem lindblad_commuting_locality (hq : 1 ≤ q) (s₀ : ℝ) (hs : SiteSquareBound F s₀)
    (R : ℕ) (hr : InteractionRange Φ R) (hc : InteractionCommutes Φ) :
    SystemLocality (lindbladSystem q β κ hκ Φ hΦ F) (cutoffProfile R (samplerBound β κ s₀)) :=
  cutoffProfile_locality _ (lindbladSystem_bound q hq β κ hκ Φ hΦ F s₀ hs) R
    (fun h g hx hz => lindbladSystem_eq_of_far q β κ hκ Φ hΦ F hr hc h g hx hz)

theorem clock_commuting_locality (θ : ℝ) (hθ : 0 ≤ θ) (s₀ : ℝ)
    (R : ℕ) (hr : InteractionRange Φ R) (hc : InteractionCommutes Φ) :
    SystemLocality (clockSystem q β κ hκ Φ hΦ F θ) (cutoffProfile R (samplerBound β κ s₀)) :=
  cutoffProfile_locality _ (clockSystem_bound q β κ hκ Φ hΦ F θ hθ s₀) R
    (fun h g hx hz => clockSystem_eq_of_far q β κ hκ Φ hΦ F θ hr hc h g hx hz)

end StationaryStates.Common
