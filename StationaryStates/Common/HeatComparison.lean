import StationaryStates.Common.IsingRate

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

def heatFlip (β Δ : ℝ) := (1 + Real.exp (β * Δ))⁻¹

theorem heatFlip_pos (β Δ : ℝ) : 0 < heatFlip β Δ := by
  unfold heatFlip
  positivity

theorem ising_heat_ratio (β κ Δ : ℝ) :
    isingRate β κ Δ / heatFlip β Δ =
      2 * Real.exp (-(Δ^2)/κ^2) * Real.cosh (β*Δ/2) := by
  rw [heatFlip,div_inv_eq_mul,isingRate,Real.cosh_eq,Real.exp_sub,Real.exp_neg]
  rw [show Real.exp (β*Δ) = Real.exp (β*Δ/2) * Real.exp (β*Δ/2) by
    rw [← Real.exp_add,add_halves]]
  field_simp
  ring

theorem ising_heat_lower (β κ Δ : ℝ) :
    Real.exp (|Δ| * (β/2 - |Δ|/κ^2)) ≤ isingRate β κ Δ / heatFlip β Δ := by
  rw [heatFlip,div_inv_eq_mul,isingRate,mul_add,mul_one]
  rcases le_total Δ 0 with h | h
  · rw [abs_of_nonpos h,show -Δ * (β/2 - -Δ/κ^2) = -(Δ^2)/κ^2 - β*Δ/2 by ring]
    exact le_add_of_nonneg_right (by positivity)
  · rw [abs_of_nonneg h,← Real.exp_add,show Δ * (β/2 - Δ/κ^2) = -(Δ^2)/κ^2 - β*Δ/2 + β*Δ by ring]
    exact le_add_of_nonneg_left (by positivity)

theorem ising_heat_domination (β κ J Δ : ℝ) (hκ : 0 < κ)
    (h : 16*J ≤ β*κ^2) (hd : |Δ| ≤ 8*J) :
    heatFlip β Δ ≤ isingRate β κ Δ := by
  have hh : |Δ|/κ^2 ≤ β/2 := (div_le_iff₀ (by positivity : 0 < κ^2)).mpr (by linarith)
  apply (one_le_div (heatFlip_pos β Δ)).mp
  exact (Real.one_le_exp_iff.mpr (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hh))).trans
    (ising_heat_lower β κ Δ)

end StationaryStates.Common
