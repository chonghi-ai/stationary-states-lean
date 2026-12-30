import StationaryStates.Common.MatchedCDL

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (hF : ∀ x a, (F x a).IsHermitian)
    (h0 : Φ ∅ = 0) (θ : ℝ) (hθ : 0 < θ)

variable {p R₁ : ℕ} {b : ℝ} (hp : 1 ≤ p) (hpauli : PauliFamily p F)
    (hR₁ : 1 ≤ R₁) (hr₁ : GraphRange Φ R₁) (hb : 0 < b)


include hd hR hr htr h0 hp hpauli hR₁ hr₁ hb

theorem theoremB28 (hsmall : Real.sqrt 8 * originInteractionNorm Φ ≤ b)
    (input : CDLInput d q p R₁ α b false BoxDivergenceDecay) :
    ∃ k : ℝ, 0 < k ∧
      BoxMixingRate (lindbladBoxes litBeta litKappa litKappa_pos Φ hΦ F) (gibbsBoxes litBeta Φ hΦ) (Real.sqrt (2 * (gibbsVolumeRate q litBeta (originInteractionNorm Φ)))) (1/2) (k/(2*litRate)) ∧
      MatchedLimit Φ hΦ (lindbladSystem q litBeta litKappa litKappa_pos Φ hΦ F) (k/(2*litRate)) := by
  obtain ⟨k,hk,hg⟩ := cdl_specialize Φ hΦ F hd R hr htr h0 hp hpauli hR₁ hr₁ hb (Or.inr hsmall) input
  exact ⟨k,hk,cdl_box_rate Φ hΦ F R hr htr hg,
    theoremB28_of_CDL Φ hΦ F hd (NeZero.pos q) R hR hr htr hpauli.translates hpauli.hermitian hk hg⟩

include hθ in
theorem theoremB29 (hcase : (d = 1 ∧ R₁ = 1) ∨ Real.sqrt 8 * originInteractionNorm Φ ≤ b)
    (input : CDLInput d q p R₁ α b true BoxRenyiDecay) :
    ∃ k : ℝ, 0 < k ∧
      BoxMixingRate (clockBoxes litBeta litKappa litKappa_pos Φ hΦ F θ) (gibbsBoxes litBeta Φ hΦ) (2 * Real.sqrt (gibbsVolumeRate q litBeta (originInteractionNorm Φ))) (1/2)
        ((clockFactor litBeta litKappa θ (F 0)) * k/(2*litRate)) ∧
      MatchedLimit Φ hΦ (clockSystem q litBeta litKappa litKappa_pos Φ hΦ F θ) ((clockFactor litBeta litKappa θ (F 0)) * k/(2*litRate)) := by
  obtain ⟨k,hk,hg⟩ := cdl_specialize Φ hΦ F hd R hr htr h0 hp hpauli hR₁ hr₁ hb (chain:=true)
    (hcase.imp_left (fun h => ⟨rfl,h⟩)) input
  exact ⟨k,hk,cdl_clock_rate Φ hΦ F R hr htr hpauli.translates hpauli.hermitian h0 θ hθ hg,
    theoremB29_of_CDL Φ hΦ F hd (NeZero.pos q) R hR hr htr hpauli.translates hpauli.hermitian
      h0 θ hθ hk (hpauli.nonzero hp) hg⟩

end StationaryStates.Common
