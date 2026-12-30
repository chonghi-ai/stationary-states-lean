import StationaryStates.Common.BoxAverage

/-! Degeneracy and two opposite nonzero energy gaps in the complex frame of Batch 12. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory

/-- All entries, including the off-diagonal ones, have gap zero for H = I. -/
theorem probe_flat_flow (t : ℝ) (A : Obs (Fin 2)) :
    boxEvolution 1 t A = A := by
  have hd : basisChange probeU 1 = diagonal (fun _ => ((1 : ℝ) : ℂ)) := by
    simp [Matrix.diagonal_one]
  apply EquivLike.injective (basisChange probeU)
  apply Matrix.ext
  intro i j
  rw [boxEvolution_entry 1 (fun _ => 1) probeU hd]
  simp

theorem probe_flat_average (φ : ℝ → ℂ) (hφ : Integrable φ volume) (A : Obs (Fin 2)) :
    boxAverage 1 φ A = kernelHat φ 0 • A := by
  have hd : basisChange probeU 1 = diagonal (fun _ => ((1 : ℝ) : ℂ)) := by
    simp [Matrix.diagonal_one]
  apply EquivLike.injective (basisChange probeU)
  rw [boxAverage_basis 1 Matrix.isHermitian_one (fun _ => 1) probeU hd φ hφ, map_smul]
  apply Matrix.ext
  intro i j
  simp [energyFilter]

def probeZ : Obs (Fin 2) := !![1, 0; 0, -1]

theorem probeZ_basis : basisChange probeU probeZ = !![0, 1; 1, 0] := by
  rw [basisChange_apply]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [probeU, probeZ, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def,
      Complex.mul_re, Complex.mul_im]

/-- Unlike an even Gaussian multiplier, quarter-period phases distinguish the two signs. -/
theorem probe_flow_signs :
    basisChange probeU (boxEvolution probeH (Real.pi / 4) probeZ) 0 1 = Complex.I ∧
    basisChange probeU (boxEvolution probeH (Real.pi / 4) probeZ) 1 0 = -Complex.I := by
  have h := boxEvolution_entry probeH ![1, -1] probeU probeU_diagonalizes (Real.pi / 4) probeZ
  rw [h 0 1, h 1 0, probeZ_basis]
  constructor
  · norm_num
    convert Complex.exp_pi_div_two_mul_I using 2
    ring
  · norm_num
    convert Complex.exp_neg_pi_div_two_mul_I using 2
    ring

theorem probe_average_gaps (φ : ℝ → ℂ) (hφ : Integrable φ volume) :
    basisChange probeU (boxAverage probeH φ probeZ) =
      !![0, kernelHat φ 2; kernelHat φ (-2), 0] := by
  rw [boxAverage_basis probeH probeH_hermitian ![1, -1] probeU probeU_diagonalizes φ hφ, probeZ_basis]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [energyFilter]

theorem probe_average_gaussian :
    boxAverage probeH gaussianKernel probeZ = (Real.exp (-2) : ℂ) • probeZ := by
  apply EquivLike.injective (basisChange probeU)
  rw [boxAverage_gaussian probeH probeH_hermitian ![1, -1] probeU probeU_diagonalizes,
    map_smul, probeZ_basis]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [energyFilter, wHat]

end StationaryStates.Common
