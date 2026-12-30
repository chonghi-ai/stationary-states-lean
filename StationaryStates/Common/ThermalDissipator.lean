import StationaryStates.Common.ThermalCoefficients

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory
variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hq : 1 ≤ q) {X D D' : Finset (Fin d → ℤ)}
    (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R) (S : ℝ) (hs : 0 ≤ S)
    (ht : SiteStrength Φ S)
    {α : Type} [Fintype α] (β κ : ℝ) (hκ : 0 < κ)
include hiso hcomp hdense hΦ hq hr hR hs ht hκ

theorem thermal_jump_limit (A : E) (s : ℝ) :
    Tendsto (fun D => flowJump β κ (thermalFinite ι Φ D) A s) atTop
      (𝓝 (flowJump β κ (thermalLimit ι Φ) A s)) :=
  thermal_moving ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht
    (thermal_filter_limit ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht (tendsto_const_nhds (x := A)) _
      (fKernel_integrable β κ hκ)) s

theorem thermal_X_limit (G : α → E) :
    Tendsto (fun D => flowX β κ (thermalFinite ι Φ D) G) atTop
      (𝓝 (flowX β κ (thermalLimit ι Φ) G)) := by
  refine tendsto_finset_sum _ ?_
  intro a _
  have h := thermal_jump_limit ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht β κ hκ (G a) 0
  exact h.star.mul h

theorem thermal_K_limit (G : α → E) :
    Tendsto (fun D => flowK β κ (thermalFinite ι Φ D) G) atTop
      (𝓝 (flowK β κ (thermalLimit ι Φ) G)) :=
  thermal_filter_limit ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht
    (thermal_X_limit ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht β κ hκ G) _ (kKernel_integrable β)

theorem thermal_dissipator_limit (G : α → E) (A : E) :
    Tendsto (fun D => flowLindblad β κ (thermalFinite ι Φ D) G A) atTop
      (𝓝 (flowLindblad β κ (thermalLimit ι Φ) G A)) := by
  have hk := thermal_K_limit ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht β κ hκ G
  refine Tendsto.sub (Tendsto.sub (tendsto_finset_sum _ ?_)
    (hk.star.mul tendsto_const_nhds)) (tendsto_const_nhds.mul hk)
  intro a _
  refine weighted_tendsto (U := fun D => flowSandwich β κ (thermalFinite ι Φ D) (G a) A)
    gaussianKernel gaussianKernel_integrable
    (fun D => flowSandwich_continuous β κ _ (thermalFinite_continuous ι hiso Φ hq D) _ _)
    (Eventually.of_forall fun D s =>
      flowSandwich_norm β κ hκ _ (thermalFinite_norm ι Φ hΦ D) (G a) A s) ?_
  intro s
  have hj := thermal_jump_limit ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht β κ hκ (G a) s
  exact (hj.star.mul tendsto_const_nhds).mul hj

end StationaryStates.Common
