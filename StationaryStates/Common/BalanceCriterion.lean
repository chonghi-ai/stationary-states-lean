import StationaryStates.Common.BalanceModels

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
    {e : ℕ → ℝ} (hm : Antitone e) (he : ∀ j, 0 ≤ e j)
    (ht : Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1)*e j else 0))
    (hL : SystemLocality (lindbladSystem q β κ hκ Φ hΦ F) e) (hC : SystemLocality (clockSystem q β κ hκ Φ hΦ F θ) e)

include hβ hd hq hR hr htr hf hF h0 hθ hm he ht hL hC hgen in
theorem propositionB66 {L : ℕ → ℕ} (hsc : ScaleCriterion d R (balanceVolume β Φ) e L) :
    ∀ ν, (QuasiStationary (lindbladSystem q β κ hκ Φ hΦ F) ν ↔ DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ν) ∧
      (QuasiStationary (clockSystem q β κ hκ Φ hΦ F θ) ν ↔ DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ν) := by
  have hdec := translated_scale_decay β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF h0 θ hθ hm he ht hL hC hsc
  intro ν
  exact ⟨lindblad_kms_of_decay β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen h0 hdec.1 ν,
    clock_kms_of_decay β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen h0 θ hθ hdec.2 ν⟩

end StationaryStates.Common
