import StationaryStates.Batch06

/-! Strict positivity of the two distinct quadratic forms used in Batch 07. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The two-sided weight gives a Hilbert–Schmidt square after multiplying by
the two square roots. Their cancellability keeps a nonzero input nonzero. -/
theorem twoSidedTrace_pos {P Q A : Obs ι} (hp : P.PosDef) (hq : Q.PosDef) (hA : A ≠ 0) :
    0 < (Aᴴ * (P * A * Q)).trace.re := by
  let B := CFC.sqrt P
  let C := CFC.sqrt Q
  have hb : B.PosDef := hp.isStrictlyPositive.sqrt.posDef
  have hc : C.PosDef := hq.isStrictlyPositive.sqrt.posDef
  have hb2 : B * B = P := CFC.sqrt_mul_sqrt_self P hp.posSemidef.nonneg
  have hc2 : C * C = Q := CFC.sqrt_mul_sqrt_self Q hq.posSemidef.nonneg
  have hn : B * A * C ≠ 0 := by
    intro hz
    apply hA
    apply hb.isUnit.mul_left_cancel
    apply hc.isUnit.mul_right_cancel
    rw [hz, Matrix.mul_zero, Matrix.zero_mul]
  have he : ((B * A * C)ᴴ * (B * A * C)).trace = (Aᴴ * (P * A * Q)).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, hb.isHermitian.eq, hc.isHermitian.eq,
      Matrix.mul_assoc C, Matrix.trace_mul_comm C, ← hb2, ← hc2]
    simp only [Matrix.mul_assoc]
  rw [← he]
  apply (Complex.pos_iff.mp _).1
  exact lt_of_le_of_ne (posSemidef_conjTranspose_mul_self _).trace_nonneg
    (Ne.symm (mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hn))

theorem weightedTrace_pos (γ : Density ι) (hγ : γ.mat.PosDef) {A : Obs ι} (hA : A ≠ 0) :
    0 < (γ.mat * (Aᴴ * A)).trace.re := by
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simpa only [Matrix.one_mul] using twoSidedTrace_pos Matrix.PosDef.one hγ hA

theorem kmsForm_pos (γ : Density ι) (hγ : γ.mat.PosDef) {A : Obs ι} (hA : A ≠ 0) :
    0 < (kmsForm γ A A).re := by
  have hs : (CFC.sqrt γ.mat).PosDef := hγ.isStrictlyPositive.sqrt.posDef
  exact twoSidedTrace_pos hs hs hA

end StationaryStates.Common
