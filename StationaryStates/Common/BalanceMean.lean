import StationaryStates.Common.MeanLimit
import StationaryStates.Common.OrbitMeanDecay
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

include hd hβ in
theorem UniformBalance.mean {e : ℕ → ℝ} {T : FiniteSystem d q} {cB cA : ℝ}
    (h : UniformBalance T β Φ e R cB cA)
    (he : ∀ j, 0 ≤ e j) (K a : ℝ) (hK : 0 ≤ K) (ha : 0 < a)
    (hex : ∀ j, e j ≤ K*(1+(j:ℝ))^d * Real.exp (-a*j)) :
    MeanDecay T β Φ := by
  obtain ⟨L,hL,ht⟩ := meanCost_limit d R _ cA e hd (balanceVolume_nonneg β Φ hβ.le) h.2.1
    he K a hK ha (fun j _ => hex j)
  refine ⟨L,_,ht,?_⟩
  intro μ hμ hst hsize i
  exact (h.2.2 μ hμ hst hsize i (L i) (i+3*L i) le_rfl (hL i)).2.1

include hβ hd hq hR hr htr hf hF h0 hθ in
theorem translated_meanDecay : MeanDecay (lindbladSystem q β κ hκ Φ hΦ F) β Φ ∧ MeanDecay (clockSystem q β κ hκ Φ hΦ F θ) β Φ := by
  obtain ⟨e,K,a,hK,ha,hm,he,hdec,ht,hL,hC⟩ :=
    translated_finiteRange_locality β κ hκ Φ hΦ F hβ hq R hR hr htr hf θ hθ.le
  obtain ⟨h₁,h₂⟩ := translated_balance β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF h0 θ hθ hm he ht hL hC
  exact ⟨h₁.mean β hβ Φ hd R he K a hK.le ha hdec, h₂.mean β hβ Φ hd R he K a hK.le ha hdec⟩

end StationaryStates.Common
