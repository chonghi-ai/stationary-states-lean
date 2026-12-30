import StationaryStates.Batch52

/-! Gibbs multiplication and Gaussian filtering in energy coordinates.
The comparison is entrywise and allows coincident energy levels. -/
noncomputable section
namespace StationaryStates.Common
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
theorem energyGaussian_ratio (β κ : ℝ) (hκ : 0 < κ) (E : ι → ℝ) (i j : ι) :
    kernelHat (fKernel (4*β) κ) (E i - E j) *
      ((Real.exp (-β * E j) / gibbsZ β E : ℝ) : ℂ) =
    kernelHat (fKernel 0 κ) (E i - E j) *
      ((Real.exp (-β * E i) / gibbsZ β E : ℝ) : ℂ) := by
  rw [fKernel_fourier _ _ hκ, fKernel_fourier _ _ hκ,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_div_assoc, ← mul_div_assoc,
    fHat, fHat, ← Real.exp_add, ← Real.exp_add]
  ring_nf

theorem energyGaussian_balance (β κ : ℝ) (hκ : 0 < κ) (E : ι → ℝ) (B : Obs ι) :
    energyFilter E (kernelHat (fKernel (4*β) κ)) B * (energyGibbs β E).mat =
      (energyGibbs β E).mat * energyFilter E (kernelHat (fKernel 0 κ)) B := by
  ext i j
  simp only [energyGibbs, mul_diagonal, diagonal_mul, energyFilter, of_apply]
  rw [mul_right_comm, energyGaussian_ratio β κ hκ E i j]
  ring

theorem energyGaussian_pair (β κ : ℝ) (hκ : 0 < κ) (E : ι → ℝ) (Y L : Obs ι)
    (hp : (energyGibbs β E).mat * Y = L * (energyGibbs β E).mat) :
    energyFilter E (kernelHat (fKernel (4*β) κ)) Y =
      energyFilter E (kernelHat (fKernel 0 κ)) L := by
  ext i j
  have hp' := congrArg (fun A : Obs ι => A i j) hp
  simp only [energyGibbs, diagonal_mul, mul_diagonal] at hp'
  have hne : ((Real.exp (-β * E j) / gibbsZ β E : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_pos (Real.exp_pos _) (gibbsZ_pos _ _)).ne'
  apply mul_right_cancel₀ hne
  simp only [energyFilter, of_apply]
  rw [mul_right_comm, energyGaussian_ratio β κ hκ E i j, mul_assoc, hp', mul_assoc]

end StationaryStates.Common
