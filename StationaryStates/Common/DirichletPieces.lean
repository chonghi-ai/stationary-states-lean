import StationaryStates.Common.DirichletBase

/-! Energy matrix units in the original frame. Equal and repeated
energy gaps are kept separate in every finite sum. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

def jumpGap (p : ι × ι) : ℝ := hH.eigenvalues p.1 - hH.eigenvalues p.2

def jumpPiece (S : Obs ι) (p : ι × ι) : Obs ι :=
  (basisChange hH.eigenvectorUnitary).symm
    (Matrix.single p.1 p.2 (basisChange hH.eigenvectorUnitary S p.1 p.2))

theorem jumpPiece_basis (S : Obs ι) (p : ι × ι) :
    basisChange hH.eigenvectorUnitary (jumpPiece H hH S p) =
      Matrix.single p.1 p.2 (basisChange hH.eigenvectorUnitary S p.1 p.2) :=
  (basisChange hH.eigenvectorUnitary).apply_symm_apply _

include hκ hH in
theorem boxJump_components (u : ℝ) (S : Obs ι) :
    boxJump β κ u H S = ∑ p : ι × ι,
      jumpMultiplier β κ u (jumpGap H hH p) • jumpPiece H hH S p := by
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  rw [boxJump_basis β κ hκ u H hH _ _ (box_diagonal H hH), map_sum,
    Fintype.sum_prod_type]
  simp only [map_smul, jumpPiece_basis, Matrix.smul_single, smul_eq_mul, jumpGap]
  exact Matrix.matrix_eq_sum_single _

theorem jumpMultiplier_adjoint (u ν : ℝ) :
    star (jumpMultiplier β κ u (-ν)) = jumpMultiplier (-β) κ u ν := by
  have he : fHat β κ (-ν) = fHat (-β) κ ν := by
    rw [fHat, fHat, neg_sq]
    congr 1
    ring
  rw [jumpMultiplier, jumpMultiplier, he, Complex.star_def, map_mul, ← Complex.exp_conj,
    map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, neg_mul_neg]

include hκ hH in
theorem boxJump_adjoint (u : ℝ) (S : Obs ι) (hs : S.IsHermitian) :
    (boxJump β κ u H S)ᴴ = boxJump (-β) κ u H S := by
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  rw [basisChange_adjoint, boxJump_basis β κ hκ u H hH _ _ (box_diagonal H hH),
    boxJump_basis (-β) κ hκ u H hH _ _ (box_diagonal H hH)]
  apply Matrix.ext
  intro i j
  simp only [energyJump, energyFilter, Matrix.conjTranspose_apply, Matrix.of_apply, StarMul.star_mul,
    (basisChange_hermitian hH.eigenvectorUnitary hs).apply i j]
  rw [← neg_sub (hH.eigenvalues i) (hH.eigenvalues j), jumpMultiplier_adjoint, mul_comm]

include hκ hH in
theorem boxJump_zero_hermitian (u : ℝ) (S : Obs ι) (hs : S.IsHermitian) :
    (boxJump 0 κ u H S).IsHermitian := by
  rw [Matrix.IsHermitian, boxJump_adjoint 0 κ hκ H hH u S hs, neg_zero]

end StationaryStates.Common
