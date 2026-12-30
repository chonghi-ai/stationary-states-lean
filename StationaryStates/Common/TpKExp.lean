import StationaryStates.Common.TpBase

/-! The exponential respects intertwiners, including spectral projections. -/
noncomputable section
namespace StationaryStates.Common
open NormedSpace

theorem tpK_exp_move {U X Y : TpAlg} (h : U * X = Y * U) :
    U * exp X = exp Y * U := by
  have hm : SemiconjBy U X Y := h
  have hx := (exp_series_hasSum_exp' (𝕂 := ℂ) X).mul_left U
  have hy := (exp_series_hasSum_exp' (𝕂 := ℂ) Y).mul_right U
  simp only [mul_smul_comm, smul_mul_assoc, fun n => (hm.pow_right n).eq] at hx hy
  exact hx.unique hy

theorem tpK_exp_vector {P X : TpAlg} (c : ℂ) (h : X * P = c • P) :
    exp X * P = Complex.exp c • P := by
  have h' : P * algebraMap ℂ TpAlg c = X * P := by
    rw [h, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  rw [← tpK_exp_move h', ← algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

theorem tpK_exp_split {S : TpAlg} (hS : S * S = 1) (b : ℂ) :
    (2 : ℂ) • exp (b • S) =
      Complex.exp b • (1+S) + Complex.exp (-b) • (1-S) := by
  have hp : (b • S) * (1+S) = b • (1+S) := by
    rw [smul_mul_assoc, mul_add, mul_one, hS, add_comm S]
  have hm : (b • S) * (1-S) = (-b) • (1-S) := by
    rw [smul_mul_assoc, mul_sub, mul_one, hS, ← neg_sub, smul_neg, neg_smul]
  rw [← tpK_exp_vector b hp, ← tpK_exp_vector (-b) hm, ← mul_add,
    show (1+S)+(1-S) = (2 : ℂ) • (1 : TpAlg) by rw [two_smul]; abel,
    mul_smul_comm, mul_one]

end StationaryStates.Common
