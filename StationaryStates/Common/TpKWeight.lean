import StationaryStates.Common.TpKExp
import StationaryStates.Common.TpOps

/-! The signed stabilizer interaction fixes the normalization of the weights. -/
noncomputable section
namespace StationaryStates.Common
open NormedSpace

def tpKC (β : ℝ) : ℂ := ((Real.exp β + Real.exp (-β) : ℝ) : ℂ)

theorem tpKC_ne_zero (β : ℝ) : tpKC β ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  positivity

theorem tpKC_mul (β : ℝ) :
    tpKC β * (tpT β : ℂ) = (Real.exp β : ℂ) - (Real.exp (-β) : ℂ) := by
  rw [tpKC, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  apply congrArg Complex.ofReal
  rw [tpT, two_mul, Real.exp_add, Real.exp_neg]
  have hex := Real.exp_pos β
  field_simp

theorem tpK_exp_weight (β : ℝ) (i : TpIndex) :
    exp (-(β : ℂ) • tpS i) = (tpKC β / 2) • tpW β i := by
  apply smul_right_injective TpAlg (by norm_num : (2 : ℂ) ≠ 0)
  change (2 : ℂ) • exp _ = (2 : ℂ) • ((tpKC β / 2) • tpW β i)
  rw [tpK_exp_split (tpS_square i), neg_neg, smul_smul,
    show 2 * (tpKC β / 2) = tpKC β by ring,
    tpW, smul_sub (tpKC β), smul_smul, tpKC_mul, tpKC, Complex.ofReal_add, Complex.ofReal_exp,
    Complex.ofReal_exp, Complex.ofReal_neg, add_smul, sub_smul, smul_add, smul_sub]
  abel

theorem tpK_exp_weights (β : ℝ) (i j : TpIndex) :
    exp (-(β : ℂ) • (tpS i + tpS j)) =
      ((tpKC β / 2) ^ 2) • (tpW β i * tpW β j) := by
  let +nondep : NormedAlgebra ℚ TpAlg := .restrictScalars ℚ ℂ _
  rw [smul_add, exp_add_of_commute (((tpS_commute i j).smul_left _).smul_right _),
    tpK_exp_weight, tpK_exp_weight, smul_mul_assoc, mul_smul_comm, smul_smul, sq]

end StationaryStates.Common
