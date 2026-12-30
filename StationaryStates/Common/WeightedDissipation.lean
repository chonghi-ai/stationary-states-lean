import StationaryStates.Batch06

/-! Dissipation in the ordinary weighted trace. This is distinct from the KMS form. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {V : κ → Obs ι} {K : Obs ι}

/-- The product defect is a sum of commutator squares. No state is needed. -/
theorem genMap_commutator_squares (hd : DriftEq V K) (A : Obs ι) :
    genMap V K (Aᴴ * A) - (genMap V K A)ᴴ * A - Aᴴ * genMap V K A =
      ∑ i, (A * V i - V i * A)ᴴ * (A * V i - V i * A) := by
  calc
    _ = krausMap V (Aᴴ * A) - (krausMap V A)ᴴ * A - Aᴴ * krausMap V A +
        Aᴴ * (K + Kᴴ) * A := by
      simp only [genMap_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, sub_mul, mul_sub, mul_add, add_mul, Matrix.mul_assoc]
      abel
    _ = _ := by
      rw [show K + Kᴴ = ∑ i, (V i)ᴴ * V i from hd]
      simp only [krausMap_apply, Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, sub_mul, mul_sub, Matrix.mul_assoc]
      abel

/-- For the ordinary weighted trace, invariance turns the product defect into
a bound on the real part of the quadratic form. Faithfulness is unnecessary. -/
theorem weightedTrace_dissipation (γ : Density ι)
    (hv : ∀ i, V i * CFC.sqrt γ.mat = CFC.sqrt γ.mat * (V i)ᴴ)
    (hk : K * CFC.sqrt γ.mat = CFC.sqrt γ.mat * Kᴴ) (hd : DriftEq V K) (A : Obs ι) :
    (γ.mat * (Aᴴ * genMap V K A)).trace.re ≤ 0 := by
  have hzero : (γ.mat * genMap V K (Aᴴ * A)).trace = 0 := by
    rw [← genMap_dual V K, preGenMap_stationary γ hv hk hd, Matrix.zero_mul, Matrix.trace_zero]
  have hstar : (γ.mat * ((genMap V K A)ᴴ * A)).trace.re =
      (γ.mat * (Aᴴ * genMap V K A)).trace.re := by
    rw [← Complex.conj_re (γ.mat * (Aᴴ * genMap V K A)).trace, ← Complex.star_def,
      ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, γ.positive.isHermitian.eq, Matrix.trace_mul_comm]
  have hpos : 0 ≤ (γ.mat * (genMap V K (Aᴴ * A) - (genMap V K A)ᴴ * A -
      Aᴴ * genMap V K A)).trace.re := by
    rw [genMap_commutator_squares hd, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc]
    exact (Complex.nonneg_iff.mp
      (γ.positive.mul_mul_conjTranspose_same (A * V i - V i * A)).trace_nonneg).1
  rw [mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, hzero, Complex.sub_re,
    Complex.sub_re, Complex.zero_re, hstar] at hpos
  linarith only [hpos]

end StationaryStates.Common
