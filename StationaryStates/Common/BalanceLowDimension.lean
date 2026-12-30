import StationaryStates.Common.BalanceLine
import StationaryStates.Common.BalanceConstant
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

include hβ hd hq hR hr htr hf hF h0 hθ in
theorem lowDimensional_decay (hcase : d = 1 ∨ (d = 2 ∧ InteractionCommutes Φ)) :
    NestedDecay (lindbladSystem q β κ hκ Φ hΦ F) β Φ ∧ NestedDecay (clockSystem q β κ hκ Φ hΦ F θ) β Φ := by
  rcases hcase with rfl | ⟨h₂,hcomm⟩
  · obtain ⟨e,K,a,hK,ha,hm,he,hdec,ht,hL,hC⟩ :=
      translated_finiteRange_locality β κ hκ Φ hΦ F hβ hq R hR hr htr hf θ hθ.le
    obtain ⟨L,hsc⟩ := scaleCriterion_line R (balanceVolume β Φ) e he K a hK ha
      (fun j _ => by simpa only [pow_one] using hdec j)
    exact translated_scale_decay β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF h0 θ hθ hm he ht hL hC hsc
  · obtain ⟨hm,he,ht,hL,hC⟩ :=
      translated_commuting_locality β κ hκ Φ hΦ F hq R hr hcomm hf θ hθ.le
    have hz : ∀ j, R < j → cutoffWeight R (samplerBound β κ (∑ a, ‖F 0 a‖^2)) j = 0 :=
      fun j hj => if_neg (not_le.mpr hj)
    obtain ⟨L,hsc⟩ := scaleCriterion_commuting d R (balanceVolume β Φ) _ hd h₂.le hz
    exact translated_scale_decay β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF h0 θ hθ hm he ht hL hC hsc

include hβ hd hq hR hr htr hf hF h0 hθ hgen in
theorem lowDimensional_stationary (hcase : d = 1 ∨ (d = 2 ∧ InteractionCommutes Φ)) :
    ∀ ν, (QuasiStationary (lindbladSystem q β κ hκ Φ hΦ F) ν ↔ DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ν) ∧
      (QuasiStationary (clockSystem q β κ hκ Φ hΦ F θ) ν ↔ DenseKMS β (thermalLimit (quasiInclusion d q) Φ) ν) := by
  have hdec := lowDimensional_decay β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF h0 θ hθ hcase
  intro ν
  exact ⟨lindblad_kms_of_decay β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen h0 hdec.1 ν,
    clock_kms_of_decay β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen h0 θ hθ hdec.2 ν⟩

end StationaryStates.Common
