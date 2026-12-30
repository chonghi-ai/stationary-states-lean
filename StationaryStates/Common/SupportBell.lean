import StationaryStates.Batch18

/-! Testing the actual one-site clock against a two-site Bell correlation. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise Kronecker

/-- The zero Hamiltonian and a single Hermitian involution give a dephasing generator. -/
theorem timeGen_zero_involution {ι : Type} [Fintype ι] [DecidableEq ι]
    (S A : Obs ι) (hS : S.IsHermitian) (h2 : S * S = 1) :
    timeGen 1 1 one_pos 0 Matrix.isHermitian_zero (fun _ : Unit => S) A = S * A * S - A := by
  have hev (s : ℝ) (B : Obs ι) : boxEvolution 0 s B = B := by
    simp [boxEvolution]
  have hav (φ : ℝ → ℂ) (B : Obs ι) : boxAverage 0 φ B = kernelHat φ 0 • B := by
    simp [boxAverage, hev, kernelHat, integral_smul_const]
  have hj (s : ℝ) : boxJump 1 1 s 0 S = S := by
    rw [boxJump, hev, hav, fKernel_fourier 1 1 one_pos]
    simp [fHat]
  have hk : kernelHat (kKernel 1) 0 = (1 / 2 : ℂ) := by
    simpa [kernelHat] using kKernel_mass 1
  have hK : boxK 1 1 0 (fun _ : Unit => S) = (1 / 2 : ℂ) • (1 : Obs ι) := by
    simp only [boxK, boxX, hav, hk, hj, Fintype.sum_unique, hS.eq, h2]
  have hw (B : Obs ι) : (∫ s : ℝ, gaussianKernel s • B) = B := by
    rw [gaussianKernel_smul_integral (fun _ => B)]
    simp
  simp [timeGen_apply, hj, hS.eq, hw, hK]
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem probeZ_hermitian : probeZ.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [probeZ]

theorem probeZ_square : probeZ * probeZ = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [probeZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem probeZ_flip : probeZ * spinFlip * probeZ = -spinFlip := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [probeZ, spinFlip, Matrix.mul_apply, Fin.sum_univ_two] <;> rfl

theorem bell_flip_trace : (bell.mat * (spinFlip ⊗ₖ spinFlip)).trace = 1 := by
  norm_num [bell, bellKet, vecMulVec, trace, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, spinFlip, Complex.real_smul]

theorem bell_flip_conjugate :
    let W := leftEmbed (Fin 2) (Fin 2) probeZ
    W * (spinFlip ⊗ₖ spinFlip) * W = -(spinFlip ⊗ₖ spinFlip) := by
  change (probeZ ⊗ₖ (1 : Obs (Fin 2))) * (spinFlip ⊗ₖ spinFlip) *
    (probeZ ⊗ₖ (1 : Obs (Fin 2))) = _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, probeZ_flip]
  apply Matrix.ext
  intro i j
  simp

variable {S : Type} [DecidableEq S] {x y : S} (h : x ≠ y)

/-- The first-site Z jump is an involution on the pair, with a joint decay mode. -/
theorem bell_flip_mode :
    let f : ({x} : Finset S) ⊆ {x, y} := by simp
    let W := regionEmbed f 2 (singleAlgebra x 2 probeZ)
    let A := fromCoords (pairCoords h 2) (spinFlip ⊗ₖ spinFlip)
    timeGen 1 1 one_pos 0 Matrix.isHermitian_zero (fun _ : Unit => W) A =
      ((-2 : ℝ) : ℂ) • A := by
  intro f W A
  have hw : W.IsHermitian := by
    unfold Matrix.IsHermitian W
    rw [← Matrix.star_eq_conjTranspose, ← map_star, ← map_star, Matrix.star_eq_conjTranspose,
      probeZ_hermitian.eq]
  have h2 : W * W = 1 := by
    unfold W
    rw [← map_mul, ← map_mul, probeZ_square, map_one, map_one]
  have he : W = fromCoords (pairCoords h 2) (leftEmbed (Fin 2) (Fin 2) probeZ) :=
    regionEmbed_atFirst h probeZ
  have hc : W * A * W = -A := by
    unfold A
    rw [he, ← map_mul, ← map_mul, bell_flip_conjugate, map_neg]
  rw [timeGen_zero_involution W A hw h2, hc, Complex.ofReal_neg, Complex.ofReal_ofNat,
    neg_smul, two_smul]
  abel

/-- Only the first site is active. The two-site X-X correlation decays from 1. -/
theorem bell_dephase_trace (t : ℝ) :
    let f : ({x} : Finset S) ⊆ {x, y} := by simp
    let W := regionEmbed f 2 (singleAlgebra x 2 probeZ)
    let ρ := Density.ofCoords (pairCoords h 2) bell
    let A := fromCoords (pairCoords h 2) (spinFlip ⊗ₖ spinFlip)
    (clockPreUpdate 1 1 one_pos 0 Matrix.isHermitian_zero (fun _ : Unit => W) t ρ.mat * A).trace =
      (Real.exp (t * (-2)) : ℂ) := by
  intro f W ρ A
  have hA : (ρ.mat * A).trace = 1 :=
    (ofCoords_pairing (pairCoords h 2) bell (spinFlip ⊗ₖ spinFlip)).trans bell_flip_trace
  rw [clockUpdate_dual, clockUpdate, opExp_eigen t _ (-2) A (bell_flip_mode h),
    Matrix.mul_smul, trace_smul, hA, smul_eq_mul, mul_one]

theorem bell_dephase_ne (t : ℝ) (ht : 0 < t) :
    let f : ({x} : Finset S) ⊆ {x, y} := by simp
    let W := regionEmbed f 2 (singleAlgebra x 2 probeZ)
    let ρ := Density.ofCoords (pairCoords h 2) bell
    clockPreUpdate 1 1 one_pos 0 Matrix.isHermitian_zero (fun _ : Unit => W) t ρ.mat ≠ ρ.mat := by
  intro f W ρ he
  have htrace := bell_dephase_trace h t
  dsimp only at htrace
  rw [he, ofCoords_pairing, bell_flip_trace] at htrace
  have hl := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ht (by norm_num : (-2 : ℝ) < 0))
  exact hl.ne (Complex.ofReal_injective (htrace.symm.trans Complex.ofReal_one.symm))

end StationaryStates.Common
