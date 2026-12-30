import StationaryStates.Common.PinskerBound

/-! B one-step loss. The state after a clock update may have a kernel.
At zero mass the logarithm term is multiplied by zero, and the
coefficient estimate still holds. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pinsker_complex_semidefinite {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (w z : ℂ) (t : ℝ) :
    2*t*((x-y)*(w * star z).re) ≤
      2*((x*(Real.log x - Real.log y)-x+y)*(w * star w).re) +
      (t^2/3)*((x+2*y)*(z * star z).re) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp only [zero_mul, sub_zero, zero_add, zero_sub, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    have H (a b : ℝ) : 0 ≤ y*((2*a+t*b)^2 + (t*b)^2/3) := by positivity
    linarith only [H w.re z.re, H w.im z.im]
  · exact pinsker_complex h hy w z t

variable (σ γ : Density ι) (hγ : γ.mat.PosDef)

include hγ in
theorem relativeEntropy_variational_semidefinite (X : Obs ι) (t : ℝ) :
    2*t*((σ.mat - γ.mat) * Xᴴ).trace.re ≤ 2 * relativeEntropy σ γ +
      (t^2/3) * ((σ.mat * (X * Xᴴ)).trace.re + 2*(γ.mat * (Xᴴ * X)).trace.re) := by
  let U := σ.positive.isHermitian.eigenvectorUnitary
  let V := hγ.isHermitian.eigenvectorUnitary
  let x := σ.positive.isHermitian.eigenvalues
  let y := hγ.isHermitian.eigenvalues
  have hA := box_diagonal σ.mat σ.positive.isHermitian
  have hB := box_diagonal γ.mat hγ.isHermitian
  have he := pinsker_trace_entropy U V σ.mat γ.mat x y hA hB
    (matrixCfc_basis σ.mat σ.positive.isHermitian Real.log)
    (matrixCfc_basis γ.mat hγ.isHermitian Real.log)
  rw [Matrix.trace_sub, σ.normalized, γ.normalized, sub_self, Complex.zero_re, sub_zero] at he
  rw [pinsker_trace_diff U V σ.mat γ.mat x y hA hB, relativeEntropy, he,
    pinsker_trace_weight U V σ.mat γ.mat x y hA hB]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    pinsker_complex_semidefinite (σ.positive.eigenvalues_nonneg i) (hγ.eigenvalues_pos j)
      (pinskerMix U V 1 i j) (pinskerMix U V X i j) t


include hγ in
theorem relativeEntropy_nonneg_semidefinite : 0 ≤ relativeEntropy σ γ := by
  have h := relativeEntropy_variational_semidefinite σ γ hγ 0 0
  simpa using h

end StationaryStates.Common
