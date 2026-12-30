import StationaryStates.Common.HeatComparison

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {ι : Type} (β κ J : ℝ)

theorem heat_form_comparison (hκ : 0 < κ) (h : 16*J ≤ β*κ^2)
    (s : Finset ι) (E μ u : ι → ℝ)
    (he : ∀ i ∈ s, |E i| ≤ 8*J) (hμ : ∀ i ∈ s, 0 ≤ μ i) :
    ∑ i ∈ s, μ i * heatFlip β (E i) * (u i)^2 ≤
      ∑ i ∈ s, μ i * isingRate β κ (E i) * (u i)^2 :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ising_heat_domination β κ J (E i) hκ h (he i hi))
      (hμ i hi)) (sq_nonneg _)

def IsingRateConditions (β J : ℝ) (r : ℝ → ℝ) : Prop :=
  (∀ E, 0 < r E) ∧ (∀ E, r E = Real.exp (-β*E) * r (-E)) ∧
    (r (-8*J) ≥ r (-4*J) ∧ r (-4*J) ≥ r 0 ∧ r 0 ≥ r (4*J) ∧ r (4*J) ≥ r (8*J)) ∧
    ∀ E, |E| ≤ 8*J → heatFlip β E ≤ r E

theorem ising_rate_conditions_iff (hκ : 0 < κ) (hJ : 0 < J) :
    IsingRateConditions β J (isingRate β κ) ↔ 24*J ≤ β*κ^2 := by
  rw [IsingRateConditions,isingRate_order_iff β κ J hκ hJ]
  exact ⟨fun h => h.2.2.1,fun h =>
    ⟨isingRate_pos β κ,isingRate_balance β κ,h,
      fun E => ising_heat_domination β κ J E hκ (by linarith)⟩⟩

end StationaryStates.Common
