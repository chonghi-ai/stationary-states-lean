import StationaryStates.Common.ThermalCoefficients

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory

variable {E : Type} [CStarAlgebra E]
variable {α : Type} [Fintype α] (β κ : ℝ) (hκ : 0 < κ)
    (τ : E → ℝ → E) (hn : ∀ A t, ‖τ A t‖ = ‖A‖) (hc : ∀ A, Continuous (τ A))

include hκ hn hc

theorem flowLindblad_continuous (G : α → E) : Continuous (flowLindblad β κ τ G) := by
  rw [continuous_iff_continuousAt]
  intro A
  have ha : Tendsto (fun B : E => B) (𝓝 A) (𝓝 A) := tendsto_id
  refine Tendsto.sub (Tendsto.sub (tendsto_finset_sum _ ?_)
    (tendsto_const_nhds.mul ha)) (ha.mul tendsto_const_nhds)
  intro a _
  let k := kernelMass (fKernel β κ) * ‖G a‖
  have hk : 0 ≤ k := mul_nonneg (kernelMass_nonneg _) (norm_nonneg _)
  refine weighted_tendsto (U := fun B => flowSandwich β κ τ (G a) B)
    gaussianKernel gaussianKernel_integrable
    (fun B => flowSandwich_continuous β κ τ hc (G a) B)
    (B := k * (‖A‖+1) * k) ?_ ?_
  · filter_upwards [norm_eventual_cap ha] with B hB s
    exact (flowSandwich_norm β κ hκ τ hn (G a) B s).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hk) hk)
  · intro s
    exact (tendsto_const_nhds.mul ha).mul tendsto_const_nhds

end StationaryStates.Common
