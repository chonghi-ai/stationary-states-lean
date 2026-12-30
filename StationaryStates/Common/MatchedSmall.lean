import StationaryStates.Common.ChainNormalize

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (hF : ∀ x a, (F x a).IsHermitian)
    (h0 : Φ ∅ = 0) (θ : ℝ) (hθ : 0 < θ)

variable {p R₁ : ℕ} {b : ℝ} (hp : 1 ≤ p) (hpauli : PauliFamily p F)
    (hR₁ : 1 ≤ R₁) (hr₁ : GraphRange Φ R₁) (hb : 0 < b)


include hd htr h0 hp hpauli hR₁ hr₁ hb

theorem theoremB28_graph (hsmall : Real.sqrt 8 * originInteractionNorm Φ ≤ b)
    (input : CDLInput d q p R₁ α b false BoxDivergenceDecay) :
    ∃ k : ℝ, 0 < k ∧
      BoxMixingRate (lindbladBoxes litBeta litKappa litKappa_pos Φ hΦ F) (gibbsBoxes litBeta Φ hΦ) (Real.sqrt (2 * (gibbsVolumeRate q litBeta (originInteractionNorm Φ)))) (1/2) (k/(2*litRate)) ∧
      MatchedLimit Φ hΦ (lindbladSystem q litBeta litKappa litKappa_pos Φ hΦ F) (k/(2*litRate)) := by
  exact theoremB28 Φ hΦ F hd R₁ hR₁ hr₁.range htr h0 hp hpauli hR₁ hr₁ hb hsmall input

include hθ in
theorem theoremB29_small (hsmall : Real.sqrt 8 * originInteractionNorm Φ ≤ b)
    (input : CDLInput d q p R₁ α b false BoxRenyiDecay) :
    ∃ k : ℝ, 0 < k ∧
      BoxMixingRate (clockBoxes litBeta litKappa litKappa_pos Φ hΦ F θ) (gibbsBoxes litBeta Φ hΦ) (2 * Real.sqrt (gibbsVolumeRate q litBeta (originInteractionNorm Φ))) (1/2)
        ((clockFactor litBeta litKappa θ (F 0)) * k/(2*litRate)) ∧
      MatchedLimit Φ hΦ (clockSystem q litBeta litKappa litKappa_pos Φ hΦ F θ) ((clockFactor litBeta litKappa θ (F 0)) * k/(2*litRate)) := by
  obtain ⟨k,hk,hg⟩ := cdl_specialize Φ hΦ F hd R₁ hr₁.range htr h0 hp hpauli hR₁ hr₁ hb (chain:=false)
    (Or.inr hsmall) input
  exact ⟨k,hk,cdl_clock_rate Φ hΦ F R₁ hr₁.range htr hpauli.translates hpauli.hermitian h0 θ hθ hg,
    theoremB29_of_CDL Φ hΦ F hd (NeZero.pos q) R₁ hR₁ hr₁.range htr hpauli.translates hpauli.hermitian
      h0 θ hθ hk (hpauli.nonzero hp) hg⟩

end StationaryStates.Common
