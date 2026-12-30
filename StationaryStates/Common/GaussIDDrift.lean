import StationaryStates.Common.GaussIDMatrix

/-! B L1756–1768. The integrated jump square, the coherent term in a
diagonalizing frame, and the corresponding two drift factors. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory
open ProbabilityTheory Matrix
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {b : ℝ} (hb : 0 < b) (H : Obs ι) (hH : H.IsHermitian)
    (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ)))
variable {α : Type} [Fintype α] (S : α → Obs ι)

def litQ (b : ℝ) (H : Obs ι) (S : α → Obs ι) : Obs ι :=
  ∑ a, ∫ ω, litSquare b H (S a) ω

def litG (b : ℝ) (E : ι → ℝ) (U : unitary (Obs ι)) (Q : Obs ι) : Obs ι :=
  (basisChange U).symm (energyFilter E
    (fun ν => (Complex.I / 2) * (Real.tanh (b * ν / 4) : ℂ)) (basisChange U Q))

def litK (b : ℝ) (E : ι → ℝ) (U : unitary (Obs ι)) (Q : Obs ι) : Obs ι :=
  (1/2 : ℂ) • Q + Complex.I • litG b E U Q

theorem litG_basis (Q : Obs ι) (i j : ι) :
    basisChange U (litG b E U Q) i j =
      Complex.I / 2 * (Real.tanh (b * (E i - E j) / 4) : ℂ) * basisChange U Q i j := by
  rw [litG, StarAlgEquiv.apply_symm_apply]
  rfl

theorem litK_entry (Q : Obs ι) (i j : ι) :
    basisChange U (litK b E U Q) i j =
      ((1 / (1 + Real.exp (litBeta * (litScaledEnergy b E i - litScaledEnergy b E j) / 2)) :
        ℝ) : ℂ) * basisChange U Q i j := by
  rw [litK, map_add, map_smul, map_smul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, litG_basis, litScaledEnergy, litScaledEnergy,
    ← mul_sub, ← lit_tanh_weight]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [← mul_assoc Complex.I, ← mul_assoc Complex.I, ← mul_div_assoc, Complex.I_mul_I]
  ring

include hb hH hd in
theorem litQ_basis :
    basisChange U (litQ b H S) = (litRate : ℂ) •
      energyR litBeta litKappa (litScaledEnergy b E) (fun a => basisChange U (S a)) := by
  rw [litQ, energyR_gaussian_average, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => (litSquare_basis hb H hH E U hd (S a)).2

include hb hH hd in
theorem litK_basis :
    basisChange U (litK b E U (litQ b H S)) = (litRate : ℂ) •
      energyK litBeta litKappa (litScaledEnergy b E) (fun a => basisChange U (S a)) := by
  ext i j : 2
  rw [litK_entry, litQ_basis hb H hH E U hd, Matrix.smul_apply, smul_eq_mul,
    Matrix.smul_apply, smul_eq_mul]
  simp only [energyK, energyR, energyFilter, Matrix.of_apply, kHat, Complex.ofReal_div,
    Complex.ofReal_one]
  ring

include hb hH hd in
theorem litK_add_adjoint :
    litK b E U (litQ b H S) + (litK b E U (litQ b H S))ᴴ = litQ b H S := by
  apply EquivLike.injective (basisChange U)
  rw [map_add, basisChange_adjoint, litK_basis hb H hH E U hd, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, ← smul_add, energyK_add_adjoint,
    litQ_basis hb H hH E U hd]

include hb hH hd in
theorem litK_adjoint :
    (litK b E U (litQ b H S))ᴴ = (1/2 : ℂ) • litQ b H S -
      Complex.I • litG b E U (litQ b H S) := by
  apply add_left_cancel (a := litK b E U (litQ b H S))
  rw [litK_add_adjoint hb H hH E U hd]
  unfold litK
  module

end StationaryStates.Common
