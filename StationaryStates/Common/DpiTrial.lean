import StationaryStates.Common.DpiWeight

/-! At every parameter t the integrand is the supremum of a quadratic
form. Completing the square gives the maximizer entry by entry. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (σ γ : Density ι)

def dpiTrial (t : ℝ) (X : Obs ι) :=
  2*((σ.mat - γ.mat)*Xᴴ).trace.re -
    (t*(σ.mat*(X*Xᴴ)).trace.re + (1-t)*(γ.mat*(Xᴴ*X)).trace.re)

def dpiGain (x y t : ℝ) (w z : ℂ) :=
  2*((x-y)*(w*star z).re) - dpiLine x y t * (z*star z).re

theorem dpiGain_le {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (w z : ℂ) :
    dpiGain x y t w z ≤ dpiKernel x y t * (w * star w).re := by
  have hp := dpiLine_pos hx hy ht
  rw [dpiGain, dpiKernel, div_mul_eq_mul_div, le_div_iff₀ hp]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linarith only [sq_nonneg ((x-y)*w.re - dpiLine x y t*z.re),
    sq_nonneg ((x-y)*w.im - dpiLine x y t*z.im)]

theorem dpiGain_max {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (w : ℂ) :
    dpiGain x y t w ((((x-y)/dpiLine x y t : ℝ) : ℂ)*w) =
      dpiKernel x y t * (w * star w).re := by
  have hp := dpiLine_pos hx hy ht
  simp only [dpiGain, dpiKernel, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero]
  field_simp
  ring

theorem dpiTrial_sum (t : ℝ) (X : Obs ι) :
    let A := σ.positive.isHermitian
    let B := γ.positive.isHermitian
    let M := pinskerMix A.eigenvectorUnitary B.eigenvectorUnitary
    dpiTrial σ γ t X = ∑ i, ∑ j, dpiGain (A.eigenvalues i) (B.eigenvalues j) t
      (M 1 i j) (M X i j) := by
  intro A B M
  let U := A.eigenvectorUnitary
  let V := B.eigenvectorUnitary
  have hA := box_diagonal σ.mat A
  have hB := box_diagonal γ.mat B
  rw [dpiTrial, pinsker_trace_diff U V _ _ _ _ hA hB, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm γ.mat, ← Matrix.trace_mul_cycle X γ.mat Xᴴ,
    pinskerPair_sum U V (σ.mat * X) X, pinskerPair_sum U V (X * γ.mat) X]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    pinskerPair_left U V _ _ hA, pinskerPair_right U V _ _ hB]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold dpiGain dpiLine pinskerPair M U V
  ring

end StationaryStates.Common
