import StationaryStates.Common.EnergyGibbs
import StationaryStates.Common.EnergyCoefficients

/-! Coefficient relations for A, §2 and Lemma 3.1, and B, §2.
The matrix square root is that of the normalized density. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped MatrixOrder
variable {ι α : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Any multiplier with the Gibbs reversal law sends a Hermitian input to
a matrix intertwining its adjoint with the Gibbs square root. -/
theorem energyFilter_balance (β : ℝ) (E : ι → ℝ) (m : ℝ → ℂ)
    (hm : ∀ ν, m ν = (Real.exp (-β * ν / 2) : ℂ) * star (m (-ν)))
    (A : Obs ι) (hA : A.IsHermitian) :
    let S := CFC.sqrt (energyGibbs β E).mat
    energyFilter E m A * S = S * (energyFilter E m A)ᴴ := by
  intro S
  unfold S
  rw [energyGibbs_sqrt]
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply,
    energyFilter, Matrix.of_apply, StarMul.star_mul, hA.apply]
  rw [hm (E i - E j), neg_sub, gibbsEntryRoot_ratio β E i j, Complex.ofReal_mul]
  ring

/-- The phase works for every real time, including across degenerate levels. -/
theorem energyJump_balance (β κ s : ℝ) (E : ι → ℝ) (A : Obs ι) (hA : A.IsHermitian) :
    let S := CFC.sqrt (energyGibbs β E).mat
    energyJump β κ s E A * S = S * (energyJump β κ s E A)ᴴ :=
  energyFilter_balance β E (jumpMultiplier β κ s) (jumpMultiplier_balance β κ s) A hA

/-- No condition on F is needed here: X is a sum of adjoint products. -/
theorem energyK_balance [Fintype α] (β κ : ℝ) (E : ι → ℝ) (F : α → Obs ι) :
    let S := CFC.sqrt (energyGibbs β E).mat
    energyK β κ E F * S = S * (energyK β κ E F)ᴴ := by
  refine energyFilter_balance β E (fun ν => (kHat β ν : ℂ)) ?_ _ (energyX_hermitian β κ E F)
  intro ν
  dsimp only
  rw [kHat_balance β ν, Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]

end StationaryStates.Common
