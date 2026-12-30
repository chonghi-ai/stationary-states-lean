import StationaryStates.Common.DirichletCorrelation

/-! A Lemma 5.2. The real part of the sum can be averaged with its
transpose. The hyperbolic cosine then changes q₀ into qₛ exactly. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {ξ : Type} [Fintype ξ] (σ : Obs ι) (ν : ξ → ℝ) (C : ξ → Obs ι)

theorem epSymbol_scalar (β s x y : ℝ) :
    entropySymbol β 0 (y-x) * Real.exp (β*s*y) +
      entropySymbol β 0 (x-y) * Real.exp (β*s*x) =
      2 * (entropySymbol β s (y-x) * Real.exp (β*(s/2)*x + β*(s/2)*y)) := by
  have he : entropySymbol β 0 (x-y) = entropySymbol β 0 (y-x) := by
    rw [entropySymbol_zero, entropySymbol_zero, ← neg_sub y x, wHat, wHat, neg_sq,
      mul_neg, neg_div 4, Real.cosh_neg]
  have hw : Real.exp (β*s*y) + Real.exp (β*s*x) =
      2 * Real.cosh (β*s*(y-x)/2) * Real.exp (β*(s/2)*x + β*(s/2)*y) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ (by norm_num), add_mul, ← Real.exp_add,
      ← Real.exp_add]
    congr 2 <;> ring
  rw [he, ← mul_add, hw, entropySymbol_shift β s]
  ring

omit [Fintype ξ] in
theorem epSymbol_pair (β s : ℝ) (i j : ξ) :
    ((entropySymbol β 0 (epGap ν (i,j)) : ℂ) *
      epAmplitude σ ν C s 0 (β*s) (i,j)).re +
    ((entropySymbol β 0 (epGap ν (j,i)) : ℂ) *
      epAmplitude σ ν C s 0 (β*s) (j,i)).re =
      2 * ((entropySymbol β s (epGap ν (i,j)) : ℂ) *
        epAmplitude σ ν C s (β*(s/2)) (β*(s/2)) (i,j)).re := by
  simp only [epGap, epAmplitude, zero_mul, zero_add, Complex.re_ofReal_mul]
  have he : (epKernel σ s (C j) (C i)).re = (epKernel σ s (C i) (C j)).re := by
    rw [← epKernel_conj, Complex.star_def, Complex.conj_re]
  rw [he, ← mul_assoc, ← mul_assoc _ (Real.exp (β*s*ν i)), ← add_mul,
    epSymbol_scalar]
  ring

theorem epAverage_symmetry (β s : ℝ) :
    (epAverage β 0 (epGap ν) (epAmplitude σ ν C s 0 (β*s))).re =
      (epAverage β s (epGap ν) (epAmplitude σ ν C s (β*(s/2)) (β*(s/2)))).re := by
  simp only [epAverage, Complex.re_sum, Fintype.sum_prod_type]
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    epSymbol_pair σ ν C β s i j

end StationaryStates.Common
