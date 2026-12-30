import StationaryStates.Common.OperatorExp

/-! A nontrivial off-diagonal mode of a fully degenerate two-level box. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

/-- With H = I and one jump diag(2,0), the matrix unit E₀₁ has eigenvalue −2 in both pictures. -/
theorem clock_flat_action :
    let A : Obs (Fin 2) := Matrix.single 0 1 1
    timeGen 1 1 one_pos 1 Matrix.isHermitian_one jumpProbe A = (-2 : ℂ) • A ∧
    timePreGen 1 1 one_pos 1 Matrix.isHermitian_one jumpProbe A = (-2 : ℂ) • A := by
  intro A
  obtain ⟨hL, hP⟩ := time_flat 1 1 one_pos jumpProbe A A
  rw [hL, hP]
  simp only [Fintype.sum_unique, (jumpProbe_hermitian _).eq, and_self]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, Matrix.single_apply, jumpProbe, probeZ, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- The actual operator exponentials multiply E₀₁ by the same real scalar. -/
theorem clock_flat_exp (θ : ℝ) :
    let A : Obs (Fin 2) := Matrix.single 0 1 1
    opExp θ (timeGen 1 1 one_pos 1 Matrix.isHermitian_one jumpProbe) A =
      (Real.exp (θ * (-2)) : ℂ) • A ∧
    opExp θ (timePreGen 1 1 one_pos 1 Matrix.isHermitian_one jumpProbe) A =
      (Real.exp (θ * (-2)) : ℂ) • A := by
  intro A
  exact ⟨opExp_eigen θ _ (-2) A (by simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat] using clock_flat_action.1),
    opExp_eigen θ _ (-2) A (by simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat] using clock_flat_action.2)⟩

end StationaryStates.Common
