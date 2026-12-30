import StationaryStates.Common.MatchedLimit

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

include hd hq hR hr htr hf hF

theorem theoremB27_of_GGW {a : ℝ} (ha : 0 < a)
    (h : BoxDivergenceDecay (gaussianBoxes Φ hΦ (fun x a => (q:ℂ)⁻¹ • F x a)) (gibbsBoxes litBeta Φ hΦ) (2*a)) :
    MatchedLimit Φ hΦ (lindbladSystem q litBeta litKappa litKappa_pos Φ hΦ F) (a*q^2/litRate) := by
  have hs := litRate_pos
  have ht := translated_box_mixing litBeta litKappa litBeta_positive litKappa_pos Φ hΦ F hd hq R hR hr htr hf 0 le_rfl hF
  exact matchedLimit_of_mixing Φ hΦ ht.1 (by positivity) (Real.sqrt_nonneg _)
    (ggw_box_rate Φ hΦ F R hr htr h)

theorem theoremB28_of_CDL {k : ℝ} (hk : 0 < k)
    (h : BoxDivergenceDecay (gaussianBoxes Φ hΦ F) (gibbsBoxes litBeta Φ hΦ) k) :
    MatchedLimit Φ hΦ (lindbladSystem q litBeta litKappa litKappa_pos Φ hΦ F) (k/(2*litRate)) := by
  have hs := litRate_pos
  have ht := translated_box_mixing litBeta litKappa litBeta_positive litKappa_pos Φ hΦ F hd hq R hR hr htr hf 0 le_rfl hF
  exact matchedLimit_of_mixing Φ hΦ ht.1 (by positivity) (Real.sqrt_nonneg _)
    (cdl_box_rate Φ hΦ F R hr htr h)

include h0 hθ in
theorem theoremB29_of_CDL {k : ℝ} (hk : 0 < k) (hn : ∃ i, F 0 i ≠ 0)
    (h : BoxRenyiDecay (gaussianBoxes Φ hΦ F) (gibbsBoxes litBeta Φ hΦ) k) :
    MatchedLimit Φ hΦ (clockSystem q litBeta litKappa litKappa_pos Φ hΦ F θ) ((clockFactor litBeta litKappa θ (F 0)) * k/(2*litRate)) := by
  have hs := litRate_pos
  have hp := matched_clock_positive F θ hθ hn
  have ht := translated_box_mixing litBeta litKappa litBeta_positive litKappa_pos Φ hΦ F hd hq R hR hr htr hf θ hθ.le hF
  exact matchedLimit_of_mixing Φ hΦ ht.2 (by positivity) (by positivity)
    (cdl_clock_rate Φ hΦ F R hr htr hf hF h0 θ hθ h)

end StationaryStates.Common
