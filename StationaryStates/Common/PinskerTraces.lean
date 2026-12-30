import StationaryStates.Common.PinskerMixed

/-! Exact trace formulas for the linear, quadratic and entropy terms
that occur in the variational Pinsker bound. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (U V : unitary (Obs ι))

variable (A B : Obs ι) (x y : ι → ℝ)
    (hA : basisChange U A = diagonal (fun i => (x i : ℂ)))
    (hB : basisChange V B = diagonal (fun i => (y i : ℂ)))

include hA hB in
theorem pinsker_trace_diff (Y : Obs ι) :
    ((A - B) * Yᴴ).trace.re =
      ∑ i, ∑ j, (x i - y j) * pinskerPair U V 1 Y i j := by
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
    pinskerPair_sum U V A Y, pinskerPair_sum U V B Y]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [sub_mul, ← pinskerPair_left U V A x hA, ← pinskerPair_right U V B y hB,
    Matrix.mul_one, Matrix.one_mul]

include hA hB in
theorem pinsker_trace_weight (X : Obs ι) :
    (A * (X * Xᴴ)).trace.re + 2 * (B * (Xᴴ * X)).trace.re =
      ∑ i, ∑ j, (x i + 2*y j) * pinskerPair U V X X i j := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm B, ← Matrix.trace_mul_cycle X B Xᴴ,
    pinskerPair_sum U V (A * X) X, pinskerPair_sum U V (X * B) X]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, pinskerPair_left U V A x hA,
    pinskerPair_right U V B y hB, add_mul, mul_assoc]

include hA hB in
theorem pinsker_trace_entropy
    (hla : basisChange U (cfc Real.log A) = diagonal (fun i => (Real.log (x i) : ℂ)))
    (hlb : basisChange V (cfc Real.log B) = diagonal (fun j => (Real.log (y j) : ℂ))) :
    (A * entropyX A B).trace.re - (A-B).trace.re =
      ∑ i, ∑ j, (x i * (Real.log (x i) - Real.log (y j)) - x i + y j) *
        pinskerPair U V 1 1 i j := by
  have h (C : Obs ι) : C.trace.re = ∑ i, ∑ j, pinskerPair U V C 1 i j := by
    simpa only [Matrix.conjTranspose_one, Matrix.mul_one] using pinskerPair_sum U V C 1
  have hd := pinsker_trace_diff U V A B x y hA hB 1
  rw [Matrix.conjTranspose_one, Matrix.mul_one] at hd
  rw [hd, entropyX, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, h, h]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 := pinskerPair_left U V (cfc Real.log A) (fun i => Real.log (x i)) hla 1 1 i j
  have h2 := pinskerPair_left U V A x hA 1 1 i j
  rw [Matrix.mul_one] at h1 h2
  rw [pinskerPair_left U V A x hA, pinskerPair_right U V _ _ hlb, h1, h2]
  ring

end StationaryStates.Common
