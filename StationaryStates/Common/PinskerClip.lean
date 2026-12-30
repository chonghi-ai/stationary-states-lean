import StationaryStates.Common.OrbitJensen

/-! Clip Y to the spectral coordinates where the density loses mass.
This only increases the first-moment loss, while both second moments
of the clipped observable are bounded by the initial second moment. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem density_spectral_square (ρ : Density ι) (K : Obs ι)
    (U : unitary (Obs ι)) (a : ι → ℝ)
    (h : basisChange U K = diagonal (fun i => (a i : ℂ))) :
    (ρ.mat * (K^2)).trace.re = ∑ i, (basisChange U ρ.mat i i).re * (a i)^2 := by
  apply density_spectral_expectation ρ _ U (fun i => (a i)^2)
  rw [map_pow, h, sq, diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul, sq]

theorem pinsker_clip (ρ τ : Density ι) (Y : Obs ι) (hY : Y.PosSemidef) :
    ∃ X : Obs ι, X.IsHermitian ∧
      (Y * (ρ.mat - τ.mat)).trace.re ≤ (X * (ρ.mat - τ.mat)).trace.re ∧
      (τ.mat * (X^2)).trace.re ≤ (ρ.mat * (X^2)).trace.re ∧
      (ρ.mat * (X^2)).trace.re ≤ (ρ.mat * (Y^2)).trace.re := by
  let U := hY.isHermitian.eigenvectorUnitary
  let y := hY.isHermitian.eigenvalues
  let p := fun i => (basisChange U ρ.mat i i).re
  let q := fun i => (basisChange U τ.mat i i).re
  let x := fun i => if q i ≤ p i then y i else 0
  let X := (basisChange U).symm (diagonal (fun i => (x i : ℂ)))
  have hx : basisChange U X = diagonal (fun i => (x i : ℂ)) :=
    (basisChange U).apply_symm_apply _
  have hy : basisChange U Y = diagonal (fun i => (y i : ℂ)) := box_diagonal Y hY.isHermitian
  have hp (i : ι) : 0 ≤ p i :=
    (Complex.nonneg_iff.mp ((ρ.positive.conjTranspose_mul_mul_same (U : Obs ι)).diag_nonneg
      (i := i))).1
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · apply (basisChange U).injective
    change basisChange U Xᴴ = basisChange U X
    rw [basisChange_adjoint, hx, Matrix.diagonal_conjTranspose]
    simp
  · rw [Matrix.trace_mul_comm Y, Matrix.trace_mul_comm X, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re,
      density_spectral_expectation _ _ U y hy, density_spectral_expectation _ _ U y hy,
      density_spectral_expectation _ _ U x hx, density_spectral_expectation _ _ U x hx,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    change p i*y i - q i*y i ≤ p i*x i - q i*x i
    unfold x
    split
    · exact le_rfl
    · rename_i hi
      rw [mul_zero, mul_zero, sub_self]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right (not_le.mp hi).le (hY.eigenvalues_nonneg i))
  · rw [density_spectral_square _ _ U x hx, density_spectral_square _ _ U x hx]
    refine Finset.sum_le_sum fun i _ => ?_
    change q i * (x i)^2 ≤ p i * (x i)^2
    unfold x
    split
    · rename_i hi
      exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    · simp
  · rw [density_spectral_square _ _ U x hx, density_spectral_square _ _ U y hy]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
    unfold x
    split
    · exact le_rfl
    · simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (y i)

end StationaryStates.Common
