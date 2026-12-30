import StationaryStates.Batch13

/-! A self-adjoint input with both signs of the gap and a nonzero X off the diagonal. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

def jumpProbe (_ : Unit) : Obs (Fin 2) := 1 + probeZ

theorem jumpProbe_hermitian (a : Unit) : (jumpProbe a).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [jumpProbe, probeZ, Matrix.one_apply]

theorem jumpProbe_basis (a : Unit) :
    basisChange probeU (jumpProbe a) = !![1, 1; 1, 1] := by
  rw [jumpProbe, map_add, map_one, probeZ_basis]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

theorem jumpProbe_phases :
    energyJump 1 1 (Real.pi / 4) ![1, -1] (basisChange probeU (jumpProbe ())) 0 1 =
      Complex.I * (Real.exp (-5 / 2) : ℂ) ∧
    energyJump 1 1 (Real.pi / 4) ![1, -1] (basisChange probeU (jumpProbe ())) 1 0 =
      -Complex.I * (Real.exp (-3 / 2) : ℂ) := by
  constructor
  · norm_num [jumpProbe_basis, energyJump, energyFilter, jumpMultiplier, fHat]
    convert Complex.exp_pi_div_two_mul_I using 2
    ring
  · norm_num [jumpProbe_basis, energyJump, energyFilter, jumpMultiplier, fHat]
    rw [← neg_mul Complex.I]
    congr 1
    convert Complex.exp_neg_pi_div_two_mul_I using 2
    ring

theorem jumpProbe_averages :
    energyX 1 1 ![1, -1] (fun a => basisChange probeU (jumpProbe a)) 0 1 =
      (Real.exp (-5 / 2) : ℂ) + (Real.exp (-3 / 2) : ℂ) ∧
    energyR 1 1 ![1, -1] (fun a => basisChange probeU (jumpProbe a)) 0 1 =
      (Real.exp (-2) : ℂ) * ((Real.exp (-5 / 2) : ℂ) + (Real.exp (-3 / 2) : ℂ)) := by
  have hx : energyX 1 1 ![1, -1] (fun a => basisChange probeU (jumpProbe a)) 0 1 =
      (Real.exp (-5 / 2) : ℂ) + (Real.exp (-3 / 2) : ℂ) := by
    unfold energyX
    rw [Fintype.sum_unique, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [jumpProbe_basis, energyJump, energyFilter, jumpMultiplier, fHat, Complex.star_def,
      ← Complex.exp_conj, map_ofNat]
  refine ⟨hx, ?_⟩
  rw [energyR, energyFilter, Matrix.of_apply, hx]
  norm_num [wHat]

end StationaryStates.Common
