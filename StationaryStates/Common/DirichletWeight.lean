import StationaryStates.Common.DirichletAverage

/-! A Lemma 5.1. Scalar identity for the two crossed commutator terms
and transport of a Gibbs square root across a single frequency. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

theorem fHat_tilt_zero (ν : ℝ) :
    fHat β κ ν = Real.exp (-β*ν/4) * fHat 0 κ ν := by
  rw [fHat, fHat, ← Real.exp_add]
  congr 1
  ring

theorem dirichlet_cosh_split (ν μ : ℝ) :
    2 * Real.cosh (β*(ν+μ)/4) *
      (Real.exp (β*ν/4) * Real.exp (-β*μ/4)) =
      Real.exp (β*ν/2) + Real.exp (-β*μ/2) := by
  rw [Real.cosh_eq, mul_div_cancel₀ _ (by norm_num), ← Real.exp_add, add_mul,
    ← Real.exp_add, ← Real.exp_add]
  congr 2 <;> ring

theorem dirichlet_weight_relation (φ : ℝ → ℂ)
    (hh : ∀ v : ℝ, kernelHat φ v = (entropySymbol β 0 v : ℂ)) (ν μ : ℝ) :
    dirichletWeight gaussianKernel β κ ν μ =
      dirichletWeight φ 0 κ ν μ *
        ((Real.exp (β*ν/2) + Real.exp (-β*μ/2) : ℝ) : ℂ) := by
  have hw : kernelHat gaussianKernel (ν + μ) = (wHat (ν + μ) : ℂ) :=
    gaussianKernel_fourier _
  rw [dirichletWeight, dirichletWeight, hw, hh, entropySymbol_zero,
    fHat_tilt_zero (-β), fHat_tilt_zero β, neg_neg, neg_zero,
    ← dirichlet_cosh_split β ν μ, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  have hp := Real.cosh_pos (β * (ν+μ) / 4)
  field_simp

variable [Nonempty ι]

theorem jumpPiece_gibbs_right (S : Obs ι) (p : ι × ι) :
    let G := CFC.sqrt (boxGibbs β H hH).mat
    G * jumpPiece H hH S p =
      (Real.exp (-β * jumpGap H hH p / 2) : ℂ) • (jumpPiece H hH S p * G) := by
  intro G
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  simp only [G, map_mul, map_smul, jumpPiece_basis, boxGibbs_sqrt_basis, energyGibbs_sqrt]
  ext i j : 2
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul,
    Matrix.single_apply]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    rw [jumpGap, gibbsEntryRoot_ratio β hH.eigenvalues p.1 p.2, Complex.ofReal_mul]
    ring
  · simp

theorem jumpPiece_gibbs_left (S : Obs ι) (p : ι × ι) :
    let G := CFC.sqrt (boxGibbs β H hH).mat
    jumpPiece H hH S p * G =
      (Real.exp (β * jumpGap H hH p / 2) : ℂ) • (G * jumpPiece H hH S p) := by
  intro G
  rw [jumpPiece_gibbs_right β H hH, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
    neg_mul, neg_div, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_smul]

end StationaryStates.Common
