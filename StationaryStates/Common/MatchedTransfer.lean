import StationaryStates.Common.MatchedRescale
import StationaryStates.Common.MatchedPinsker
import StationaryStates.Common.MatchedGaussian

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

include hr htr in
theorem ggw_box_rate {a : ℝ}
    (h : BoxDivergenceDecay (gaussianBoxes Φ hΦ (fun x a => (q:ℂ)⁻¹ • F x a)) (gibbsBoxes litBeta Φ hΦ) (2*a)) :
    BoxMixingRate (lindbladBoxes litBeta litKappa litKappa_pos Φ hΦ F) (gibbsBoxes litBeta Φ hΦ)
      (Real.sqrt (2 * (gibbsVolumeRate q litBeta (originInteractionNorm Φ)))) (1/2) (a*q^2/litRate) := by
  have hs := litRate_pos
  rw [show a*(q:ℝ)^2/litRate = 2*a*(q^2/litRate)/2 by ring]
  exact divergence_box_rate litBeta litKappa litBeta_positive litKappa_pos Φ hΦ F R hr htr _
    (h.rescale _ (by positivity) (gaussian_ggw_scale Φ hΦ F))

include hr htr in
theorem cdl_box_rate {k : ℝ}
    (h : BoxDivergenceDecay (gaussianBoxes Φ hΦ F) (gibbsBoxes litBeta Φ hΦ) k) :
    BoxMixingRate (lindbladBoxes litBeta litKappa litKappa_pos Φ hΦ F) (gibbsBoxes litBeta Φ hΦ)
      (Real.sqrt (2 * (gibbsVolumeRate q litBeta (originInteractionNorm Φ)))) (1/2) (k/(2*litRate)) := by
  rw [show k/(2*litRate) = k*litRate⁻¹/2 by ring]
  exact divergence_box_rate litBeta litKappa litBeta_positive litKappa_pos Φ hΦ F R hr htr _
    (h.rescale _ (inv_nonneg.mpr litRate_pos.le) (gaussian_cdl_scale Φ hΦ F))

include h0 hr htr hF hf hθ in
theorem cdl_clock_rate {k : ℝ}
    (h : BoxRenyiDecay (gaussianBoxes Φ hΦ F) (gibbsBoxes litBeta Φ hΦ) k) :
    BoxMixingRate (clockBoxes litBeta litKappa litKappa_pos Φ hΦ F θ) (gibbsBoxes litBeta Φ hΦ)
      (2 * Real.sqrt (gibbsVolumeRate q litBeta (originInteractionNorm Φ))) (1/2) ((clockFactor litBeta litKappa θ (F 0)) * k/(2*litRate)) := by
  rw [show (clockFactor litBeta litKappa θ (F 0)) * k/(2*litRate) =
    (clockFactor litBeta litKappa θ (F 0)) * (k * litRate⁻¹)/2 by ring]
  exact renyi_box_rate litBeta litKappa litBeta_positive litKappa_pos Φ hΦ F R hr htr hf hF h0 θ hθ _
    (h.rescale _ (inv_nonneg.mpr litRate_pos.le) (gaussian_cdl_scale Φ hΦ F))

end StationaryStates.Common
