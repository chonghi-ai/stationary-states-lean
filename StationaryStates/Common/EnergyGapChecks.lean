import StationaryStates.Common.EnergyCoefficients

/-! The same input tests vanishing and nonvanishing off-diagonal energy gaps.
All entries are computed with β = κ = 1. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

def gapProbe (_ : Unit) : Obs (Fin 2) := !![1, 1; 1, 0]

theorem gapProbe_hermitian (a : Unit) : (gapProbe a).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [gapProbe]

theorem gapProbe_zero (s : ℝ) :
    energyJump 1 1 s ![0, 0] (gapProbe ()) 1 0 = 1 ∧
    energyX 1 1 ![0, 0] gapProbe 1 0 = 1 ∧
    energyR 1 1 ![0, 0] gapProbe 1 0 = 1 ∧
    energyK 1 1 ![0, 0] gapProbe 1 0 = 1 / 2 := by
  norm_num [energyJump, energyFilter, jumpMultiplier, fHat, kHat, wHat, gapProbe,
    energyX, energyR, energyK, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_unique]

theorem gapProbe_one_jump (s : ℝ) :
    energyJump 1 1 s ![0, 1] (gapProbe ()) 1 0 =
      Complex.exp (Complex.I * s) * (Real.exp (-3 / 4) : ℂ) ∧
    energyJump 1 1 0 ![0, 1] (gapProbe ()) 0 1 = (Real.exp (-1 / 4) : ℂ) := by
  norm_num [energyJump, energyFilter, jumpMultiplier, fHat, gapProbe]

theorem gapProbe_one_entries :
    energyX 1 1 ![0, 1] gapProbe 1 0 = (Real.exp (-1 / 4) : ℂ) ∧
    energyR 1 1 ![0, 1] gapProbe 1 0 = (Real.exp (-3 / 4) : ℂ) ∧
    energyK 1 1 ![0, 1] gapProbe 1 0 =
      (Real.exp (-3 / 4) : ℂ) / (1 + (Real.exp (1 / 2) : ℂ)) := by
  have hx : energyX 1 1 ![0, 1] gapProbe 1 0 = (Real.exp (-1 / 4) : ℂ) := by
    unfold energyX
    rw [Fintype.sum_unique, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [energyJump, energyFilter, jumpMultiplier, gapProbe, fHat, Complex.star_def, ← Complex.exp_conj, map_ofNat]
  have hw : (wHat 1 : ℂ) * (Real.exp (-1 / 4) : ℂ) = (Real.exp (-3 / 4) : ℂ) := by
    rw [wHat, ← Complex.ofReal_mul, ← Real.exp_add]
    norm_num
  refine ⟨hx, ?_, ?_⟩
  · simpa only [energyR, energyFilter, of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, sub_zero, hx] using hw
  · simp only [energyK, energyFilter, of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, sub_zero, hx, kHat, one_mul, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_one, div_mul_eq_mul_div, hw]

theorem gapProbe_R_ne_X :
    energyR 1 1 ![0, 1] gapProbe ≠ energyX 1 1 ![0, 1] gapProbe := by
  intro he
  have e := congrArg (fun A : Obs (Fin 2) => A 1 0) he
  change energyR 1 1 ![0, 1] gapProbe 1 0 = energyX 1 1 ![0, 1] gapProbe 1 0 at e
  rw [gapProbe_one_entries.2.1, gapProbe_one_entries.1] at e
  have h := Real.exp_injective (Complex.ofReal_injective e)
  norm_num at h

end StationaryStates.Common
