import StationaryStates.Batch52

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem coordinate_projection_norm (i : ι) :
    ‖(Matrix.single i i 1 : Obs ι)‖ = 1 := by
  let P : Obs ι := Matrix.single i i 1
  have hne : P ≠ 0 := by
    intro h
    have he := congrArg (fun X : Obs ι => X i i) h
    simp [P] at he
  have hs : star P * P = P := by
    unfold P
    rw [Matrix.star_eq_conjTranspose, conjTranspose_single, star_one,
      single_mul_single_same, one_mul]
  have h : ‖P‖ * ‖P‖ = ‖P‖ * 1 := by
    rw [← CStarRing.norm_star_mul_self, hs, mul_one]
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hne) h

theorem coordinate_matrix_norm (i j : ι) (z : ℂ) :
    ‖(Matrix.single i j z : Obs ι)‖ = ‖z‖ := by
  have he : ‖(Matrix.single i j 1 : Obs ι)‖ * ‖(Matrix.single i j 1 : Obs ι)‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, conjTranspose_single,
      star_one, single_mul_single_same, one_mul, coordinate_projection_norm]
  have h : ‖(Matrix.single i j 1 : Obs ι)‖ = 1 := by
    nlinarith [norm_nonneg (Matrix.single i j 1 : Obs ι)]
  have hz : (Matrix.single i j z : Obs ι) = z • (Matrix.single i j 1 : Obs ι) := by
    rw [smul_single,smul_eq_mul,mul_one]
  rw [hz,norm_smul,h,mul_one]

theorem coordinate_entry_bound (A : Obs ι) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  let P : Obs ι := Matrix.single i i 1
  let Q : Obs ι := Matrix.single j j 1
  have h := (norm_mul_le (P*A) Q).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le P A) (norm_nonneg Q))
  simp only [P,Q,single_mul_mul_single,one_mul,mul_one,norm_one,
    coordinate_matrix_norm] at h
  exact h

theorem coordinate_box_bound (A : Obs ι) (b : ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b) :
    ‖A‖ ≤ (Fintype.card ι : ℝ)^2 * b := by
  calc
    _ = ‖∑ i, ∑ j, (Matrix.single i j (A i j) : Obs ι)‖ := congrArg _ (matrix_eq_sum_single A)
    _ ≤ ∑ _i : ι, ∑ _j : ι, b := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      rw [coordinate_matrix_norm]
      exact hb i j
    _ = _ := by simp [sq,mul_assoc]

theorem basisChange_isometry (U : unitary (Obs ι)) (A : Obs ι) :
    ‖basisChange U A‖ = ‖A‖ := by
  letI : CStarAlgebra (Obs ι) := {}
  exact StarAlgEquiv.norm_map _ A

theorem eigenvalue_norm_bound (H : Obs ι) (hH : H.IsHermitian) (i : ι) :
    |hH.eigenvalues i| ≤ ‖H‖ := by
  have h := coordinate_entry_bound (basisChange hH.eigenvectorUnitary H) i i
  rw [basisChange_isometry,box_diagonal H hH,diagonal_apply_eq,Complex.norm_real,Real.norm_eq_abs] at h
  exact h

end StationaryStates.Common
