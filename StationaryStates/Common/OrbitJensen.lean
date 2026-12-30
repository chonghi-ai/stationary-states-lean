import StationaryStates.Common.TraceSpectrum

/-! Jensen's scalar inequality applied to the spectral measure of a
finite density. No commutation between the density and H is needed. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem density_spectral_expectation (ρ : Density ι) (K : Obs ι)
    (U : unitary (Obs ι)) (a : ι → ℝ)
    (h : basisChange U K = diagonal (fun i => (a i : ℂ))) :
    (ρ.mat * K).trace.re = ∑ i, (basisChange U ρ.mat i i).re * a i := by
  rw [← basisChange_trace U, map_mul, h, Matrix.trace, Complex.re_sum]
  simp only [diag_apply, mul_diagonal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

theorem density_exp_jensen (ρ : Density ι) (β : ℝ) (H : Obs ι) (hH : H.IsHermitian) :
    Real.exp (-β * (ρ.mat * H).trace.re) ≤
      (ρ.mat * NormedSpace.exp ((-(β : ℂ)) • H)).trace.re := by
  let U := hH.eigenvectorUnitary
  let p := fun i => (basisChange U ρ.mat i i).re
  have hp : ∀ i ∈ Finset.univ, 0 ≤ p i := fun i _ =>
    (Complex.nonneg_iff.mp ((ρ.positive.conjTranspose_mul_mul_same (U : Obs ι)).diag_nonneg
      (i := i))).1
  have hsum : ∑ i, p i = 1 := by
    simpa only [Matrix.trace, Complex.re_sum, diag_apply, Complex.one_re, p] using
      congrArg Complex.re ((basisChange_trace U ρ.mat).trans ρ.normalized)
  have hj := convexOn_exp.map_sum_le hp hsum
    fun i _ => Set.mem_univ (-β * hH.eigenvalues i)
  simp only [smul_eq_mul] at hj
  rw [density_spectral_expectation ρ H U _ (box_diagonal H hH),
    density_spectral_expectation ρ _ U (fun i => Real.exp (-β * hH.eigenvalues i))
      (thermalExp_diagonal β H _ _ (box_diagonal H hH)), Finset.mul_sum]
  simpa only [p, mul_left_comm (-β)] using hj

theorem density_exp_perturb (ρ : Density ι) (β : ℝ) (hβ : 0 ≤ β)
    (H K : Obs ι) (hH : H.IsHermitian) (E : ℝ) (he : (ρ.mat * K).trace.re = E)
    (D : ℝ) (hd : ‖H - K‖ ≤ D) :
    Real.exp (-β * E) * Real.exp (-β * D) ≤
      (ρ.mat * NormedSpace.exp ((-(β : ℂ)) • H)).trace.re := by
  refine le_trans ?_ (density_exp_jensen ρ β H hH)
  rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hβ)
  have hs := (Complex.re_le_norm _).trans ((density_trace_bound ρ (H-K)).trans hd)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, he] at hs
  linarith

end StationaryStates.Common
