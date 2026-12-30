import StationaryStates.Batch52

/-! A v5 §4. The inverse-temperature shift of a jump is a real-time
filter with the same Gaussian width and parameter −3β. This follows from
the row-minus-column energy gap, including repeated energies. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

theorem jumpMultiplier_gibbs_shift (β κ s x y : ℝ) :
    (Real.exp (-β*x) : ℂ) * jumpMultiplier (-3*β) κ s (x-y) =
      jumpMultiplier β κ s (x-y) * (Real.exp (-β*y) : ℂ) := by
  have h : Real.exp (-β*x) * fHat (-3*β) κ (x-y) =
      fHat β κ (x-y) * Real.exp (-β*y) := by
    rw [fHat, fHat, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [jumpMultiplier, jumpMultiplier, mul_left_comm,
    ← Complex.ofReal_mul, h, Complex.ofReal_mul]
  simp only [mul_assoc]

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem energyJump_gibbs_shift (β κ : ℝ) (E : ι → ℝ) (A : Obs ι) (s : ℝ) :
    (energyGibbs β E).mat * energyJump (-3*β) κ s E A =
      energyJump β κ s E A * (energyGibbs β E).mat := by
  ext i j
  simp only [energyGibbs, Matrix.diagonal_mul, Matrix.mul_diagonal,
    energyJump, energyFilter, Matrix.of_apply, Complex.ofReal_div]
  rw [div_mul_eq_mul_div, ← mul_assoc (Real.exp (-β * E i) : ℂ),
    jumpMultiplier_gibbs_shift]
  ring

theorem boxJump_gibbs_shift (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (A : Obs ι) (s : ℝ) :
    (boxGibbs β H hH).mat * boxJump (-3*β) κ s H A =
      boxJump β κ s H A * (boxGibbs β H hH).mat := by
  apply (basisChange hH.eigenvectorUnitary).injective
  change basisChange hH.eigenvectorUnitary (_ * _) = basisChange hH.eigenvectorUnitary (_ * _)
  rw [map_mul, map_mul, boxGibbs_basis, boxJump_basis _ κ hκ s H hH _ _ (box_diagonal H hH),
    boxJump_basis _ κ hκ s H hH _ _ (box_diagonal H hH), energyJump_gibbs_shift]

end StationaryStates.Common
