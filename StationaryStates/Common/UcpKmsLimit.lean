import StationaryStates.Common.UcpKmsEmbedding
import StationaryStates.Common.ThermalDissipator

/-! A v5 §4. Dominated convergence for the shifted drift over the net of
all finite sets. The two filters have parameters −3β and β. -/
noncomputable section
namespace StationaryStates.Common

open Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hq : 1 ≤ q) (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R) (S : ℝ) (hs : 0 ≤ S)
    (ht : SiteStrength Φ S)
    {α : Type} [Fintype α] (β κ : ℝ) (hκ : 0 < κ)

include hiso hcomp hdense hΦ hq hr hR hs ht hκ in
theorem thermalShiftK_limit (G : α → E) :
    Tendsto (fun D => flowShiftK β κ (thermalFinite ι Φ D) G) atTop
      (𝓝 (flowShiftK β κ (thermalLimit ι Φ) G)) := by
  have hk := thermal_K_limit ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht β κ hκ G
  refine Tendsto.sub (tendsto_finset_sum _ ?_) hk.star
  intro a _
  refine weighted_tendsto (U := fun D s =>
    flowJump (-3*β) κ (thermalFinite ι Φ D) (G a) s *
      star (flowJump β κ (thermalFinite ι Φ D) (G a) s))
    gaussianKernel gaussianKernel_integrable (fun D => ?_)
    (Eventually.of_forall fun D s =>
      flowShiftK_bound β κ hκ _ (thermalFinite_norm ι Φ hΦ D) (G a) s) ?_
  · have hc := thermalFinite_continuous ι hiso Φ hq D
    exact (hc _).mul (hc _).star
  · intro s
    exact (thermal_jump_limit ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht (-3*β) κ hκ (G a) s).mul
      (thermal_jump_limit ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht β κ hκ (G a) s).star

end StationaryStates.Common
