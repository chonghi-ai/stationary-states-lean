import StationaryStates.Common.TpKOrbit
import StationaryStates.Common.TpKWeight

/-! Two-defect KMS exchange with both weights at the far right. -/
noncomputable section
namespace StationaryStates.Common
open NormedSpace

variable {i j : TpIndex} {U : TpAlg}

theorem tpPair_exp_cancel (hp : TpPair i j U) (c : ℂ) :
    exp (c • (tpS i + tpS j)) * U * exp (c • (tpS i + tpS j)) = U := by
  let +nondep : NormedAlgebra ℚ TpAlg := .restrictScalars ℚ ℂ _
  have hu : U * (tpS i + tpS j) = -((tpS i + tpS j) * U) := by
    rw [mul_add, add_mul, hp.2.2.2.1, hp.2.2.2.2.1, neg_add]
  have hm : U * (-(c • (tpS i + tpS j))) = (c • (tpS i + tpS j)) * U := by
    rw [mul_neg, mul_smul_comm, hu, smul_neg, neg_neg, smul_mul_assoc]
  rw [← tpK_exp_move hm, mul_assoc, ← exp_add_of_commute (Commute.refl _).neg_left,
    neg_add_cancel, exp_zero, mul_one]

theorem tpPair_exp_exchange {β : ℝ} {ω : TpMean} (h : tpThermal β ω)
    (hp : TpPair i j U) (A : TpAlg) :
    ω (A * U * exp (-(β : ℂ) • (tpS i + tpS j))) =
      ω (U * A * exp (-(β : ℂ) • (tpS i + tpS j))) := by
  let +nondep : NormedAlgebra ℚ TpAlg := .restrictScalars ℚ ℂ _
  let E := exp (-(β : ℂ) • (tpS i + tpS j))
  have he : E * U * E = U := tpPair_exp_cancel hp _
  have hz : (A * E) * (U * (E * E)) = A * U * E := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc A E U, mul_assoc A (E * U) E, he]
  have hk := tpPair_kms h hp (A * E)
  rwa [two_smul, smul_add, exp_add_of_commute (Commute.refl _), hz, ← mul_assoc] at hk

/-- The KMS functional tilted by the two flipped stabilizers is cyclic for U. -/
theorem tpPair_exchange {β : ℝ} {ω : TpMean} (h : tpThermal β ω)
    {i j : TpIndex} {U : TpAlg} (hp : TpPair i j U) (A : TpAlg) :
    ω (A * U * tpW β i * tpW β j) = ω (U * A * tpW β i * tpW β j) := by
  have hk := tpPair_exp_exchange h hp A
  rw [tpK_exp_weights, mul_smul_comm, mul_smul_comm, map_smul, map_smul,
    ← mul_assoc (A * U), ← mul_assoc (U * A)] at hk
  have hc : (tpKC β / 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (tpKC_ne_zero β) (by norm_num))
  exact smul_right_injective ℂ hc hk

end StationaryStates.Common
