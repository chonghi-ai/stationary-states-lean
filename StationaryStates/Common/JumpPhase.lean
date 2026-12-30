import StationaryStates.Batch08

/-! Time dependence of the jump squares in a finite energy basis. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
variable {ι α : Type} [Fintype ι] [Fintype α]

/-- The row energy of the two jump factors cancels under conjugation. -/
theorem energyJump_square_entry (β κ s : ℝ) (E : ι → ℝ) (A : Obs ι) (i j : ι) :
    ((energyJump β κ s E A)ᴴ * energyJump β κ s E A) i j =
      Complex.exp (Complex.I * (s : ℂ) * ((E i - E j : ℝ) : ℂ)) *
        ((energyJump β κ 0 E A)ᴴ * energyJump β κ 0 E A) i j := by
  have phase (k l : ι) :
      energyJump β κ s E A k l =
        Complex.exp (Complex.I * (s : ℂ) * ((E k - E l : ℝ) : ℂ)) *
          energyJump β κ 0 E A k l := by
    simp only [energyJump, energyFilter, Matrix.of_apply, jumpMultiplier, Complex.ofReal_zero,
      mul_zero, zero_mul, Complex.exp_zero, one_mul, mul_assoc]
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hexp :
      star (Complex.exp (Complex.I * (s : ℂ) * ((E k - E i : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (s : ℂ) * ((E k - E j : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (s : ℂ) * ((E i - E j : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    congr 1
    simp only [Complex.ofReal_sub]
    ring
  rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, phase k i, phase k j,
    StarMul.star_mul, ← hexp]
  ring

/-- The same phase factors out of the entire finite family. -/
theorem energyJump_sum_entry (β κ s : ℝ) (E : ι → ℝ) (F : α → Obs ι) (i j : ι) :
    (∑ a, (energyJump β κ s E (F a))ᴴ * energyJump β κ s E (F a)) i j =
      Complex.exp (Complex.I * (s : ℂ) * ((E i - E j : ℝ) : ℂ)) * energyX β κ E F i j := by
  rw [energyX, Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => energyJump_square_entry β κ s E (F a) i j

end StationaryStates.Common
