import StationaryStates.Common.MatchedFrame

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α] [DecidableEq α]
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (hF : ∀ x a, (F x a).IsHermitian)
    (h0 : Φ ∅ = 0) (θ : ℝ) (hθ : 0 < θ)

/-- External source restricted to normalized finite Gaussian boxes.
No infinite-volume conclusion is included. -/
def GGWChainInput (q R : ℕ) [NeZero q] (J₀ : ℝ) (α : Type) [Fintype α] [DecidableEq α] : Prop :=
  2 ≤ q → 1 ≤ R → 0 < J₀ →
  ∀ (Φ : (Z : Finset (Fin 1 → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian),
    Φ ∅ = 0 → InteractionRange Φ R → SiteStrength Φ J₀ →
    ∀ F : (x : Fin 1 → ℤ) → α → LocalObs {x} q, NormalizedCouplings F →
      ∃ a : ℝ, 0 < a ∧ BoxDivergenceDecay (gaussianBoxes Φ hΦ F) (gibbsBoxes litBeta Φ hΦ) (2*a)

include hR hr htr hf h0 in
theorem theoremB27 (h₁ : d = 1) (h₂ : 2 ≤ q) (h : ChainBasis F)
    (input : GGWChainInput q R (max 1 (originInteractionNorm Φ)) α) :
    ∃ a : ℝ, 0 < a ∧
      BoxMixingRate (lindbladBoxes litBeta litKappa litKappa_pos Φ hΦ F) (gibbsBoxes litBeta Φ hΦ)
        (Real.sqrt (2 * (gibbsVolumeRate q litBeta (originInteractionNorm Φ)))) (1/2) (a*q^2/litRate) ∧
      MatchedLimit Φ hΦ (lindbladSystem q litBeta litKappa litKappa_pos Φ hΦ F) (a*q^2/litRate) := by
  subst d
  obtain ⟨hp,hS⟩ := matched_strength Φ R hr htr
  obtain ⟨a,ha,hg⟩ := input h₂ hR hp Φ hΦ h0 hr hS _ (h.normalized F hf)
  exact ⟨a,ha,ggw_box_rate Φ hΦ F R hr htr hg,
    theoremB27_of_GGW Φ hΦ F le_rfl (NeZero.pos q) R hR hr htr hf (h.hermitian F hf) ha hg⟩

end StationaryStates.Common
