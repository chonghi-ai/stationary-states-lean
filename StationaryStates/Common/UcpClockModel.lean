import StationaryStates.Common.UcpNet
import StationaryStates.Common.SiteLimitModels

/-! The clock generator on the actual quasi-local completion, at finite
support and in infinite volume. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)

include hq hf hθ in
theorem translated_clock_finite (D : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (hx : x ∈ D) :
    let I := quasiInclusion d q
    quasiSite I (clockSystem q β κ hκ Φ hΦ F θ) D x =
      ambientExp (quasiSite I (lindbladSystem q β κ hκ Φ hΦ F) D x) θ -
        ContinuousLinearMap.id ℂ (QuasiLocal d q) :=
  quasiSite_clock_eq _ quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
    hq β κ hκ Φ hΦ F _ hf.squareBound θ hθ hx

include hβ hq hR hr htr hf hθ in
theorem translated_clock_limit (x : Fin d → ℤ) :
    let I := quasiInclusion d q
    siteLimit I (clockSystem q β κ hκ Φ hΦ F θ) x =
      ambientExp (siteLimit I (lindbladSystem q β κ hκ Φ hΦ F) x) θ -
        ContinuousLinearMap.id ℂ (QuasiLocal d q) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ :=
    translated_quasiLocality β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ
  exact siteLimit_clock_eq _ quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
    hq β κ hκ Φ hΦ F _ hf.squareBound θ hθ x (h.1 x)

include hq hr hf hθ in
theorem commuting_clock_limit (hcomm : InteractionCommutes Φ) (x : Fin d → ℤ) :
    let I := quasiInclusion d q
    siteLimit I (clockSystem q β κ hκ Φ hΦ F θ) x =
      ambientExp (siteLimit I (lindbladSystem q β κ hκ Φ hΦ F) x) θ -
        ContinuousLinearMap.id ℂ (QuasiLocal d q) := by
  have h := commuting_quasiLocality β κ hκ Φ hΦ F hq R hr hf θ hθ hcomm
  exact siteLimit_clock_eq _ quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
    hq β κ hκ Φ hΦ F _ hf.squareBound θ hθ x (h.2.2.2.1.1 x)

end StationaryStates.Common
