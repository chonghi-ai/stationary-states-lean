import StationaryStates.Common.SupportBell

/-! Action of the actual one-site predual on the maximally mixed Bell marginal. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {S : Type} [DecidableEq S] (x : S)

theorem bell_site_pre_zero :
    let W := singleAlgebra x 2 probeZ
    let ρ := Density.ofCoords (singleCoords x 2) (mixed (Fin 2))
    timePreGen 1 1 one_pos 0 Matrix.isHermitian_zero (fun _ : Unit => W) ρ.mat = 0 := by
  intro W ρ
  have hw : W.IsHermitian := by
    unfold Matrix.IsHermitian W
    rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose,
      probeZ_hermitian.eq]
  have h2 : W * W = 1 := by
    unfold W
    rw [← map_mul, probeZ_square, map_one]
  have hP : timePreGen 1 1 one_pos 0 Matrix.isHermitian_zero (fun _ : Unit => W) 1 = 0 := by
    apply eq_of_trace_tests
    intro A
    rw [timeGen_dual, timeGen_zero_involution W A hw h2, Matrix.one_mul, Matrix.trace_sub,
      trace_mul_comm (W * A) W, ← Matrix.mul_assoc, h2, Matrix.one_mul, sub_self,
      Matrix.zero_mul, trace_zero]
  have hρ : ρ.mat = (2 : ℂ)⁻¹ • (1 : LocalObs {x} 2) := by
    change singleAlgebra x 2 ((Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Obs (Fin 2))) = _
    rw [← Complex.coe_smul, map_smul, map_one]
    norm_num
  rw [hρ, map_smul, hP, smul_zero]

theorem bell_site_pre_fixed (t : ℝ) :
    let W := singleAlgebra x 2 probeZ
    let ρ := Density.ofCoords (singleCoords x 2) (mixed (Fin 2))
    clockPreUpdate 1 1 one_pos 0 Matrix.isHermitian_zero (fun _ : Unit => W) t ρ.mat = ρ.mat :=
  opExp_fixed t _ _ (bell_site_pre_zero x)

end StationaryStates.Common
