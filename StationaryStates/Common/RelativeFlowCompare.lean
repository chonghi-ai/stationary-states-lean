import StationaryStates.Common.RelativeFlowPhase

/-! Compare two relative unitaries. Only the difference of the evolutions of P
survives in the derivative. No commutativity between H and P is used. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem relativeUnitary_left_deriv (H P : Obs ι) (t : ℝ) :
    HasDerivAt (relativeUnitary H (H - P))
      (Complex.I • (boxEvolution H t P * relativeUnitary H (H - P) t)) t := by
  refine (relativeUnitary_deriv H (H - P) t).congr_deriv ?_
  rw [sub_sub_cancel, relativePhase_evolution, relativeUnitary,
    Matrix.mul_assoc _ (relativePhase H (-t)), ← Matrix.mul_assoc (relativePhase H (-t)),
    relativePhase_cancel, Matrix.one_mul]

theorem relativeUnitary_right_deriv (H P : Obs ι) (t : ℝ) :
    HasDerivAt (relativeUnitary (H - P) H)
      (-(Complex.I • (relativeUnitary (H - P) H t * boxEvolution H t P))) t := by
  refine (relativeUnitary_deriv (H - P) H t).congr_deriv ?_
  rw [show H - P - H = -P by abel, Matrix.mul_neg, Matrix.neg_mul, smul_neg,
    relativePhase_evolution, relativeUnitary,
    ← Matrix.mul_assoc _ _ (relativePhase H (-t)), ← Matrix.mul_assoc _ _ P,
    Matrix.mul_assoc _ (relativePhase H (-t)) (relativePhase H t),
    relativePhase_cancel, Matrix.mul_one]

def relativeComparison (H' H P : Obs ι) (t : ℝ) : Obs ι :=
  relativeUnitary (H' - P) H' t * relativeUnitary H (H - P) t

theorem relativeComparison_zero (H' H P : Obs ι) :
    relativeComparison H' H P 0 = 1 := by
  rw [relativeComparison, relativeUnitary_zero, relativeUnitary_zero, Matrix.mul_one]

theorem relativeComparison_deriv (H' H P : Obs ι) (t : ℝ) :
    HasDerivAt (relativeComparison H' H P)
      (Complex.I • (relativeUnitary (H' - P) H' t *
        (boxEvolution H t P - boxEvolution H' t P) * relativeUnitary H (H - P) t)) t := by
  refine ((relativeUnitary_right_deriv H' P t).fun_mul
    (relativeUnitary_left_deriv H P t)).congr_deriv ?_
  rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul,
    smul_sub, Matrix.mul_assoc _ (boxEvolution H t P), add_comm, ← sub_eq_add_neg]

theorem relativeComparison_speed (H' H P : Obs ι) (hH' : H'.IsHermitian)
    (hH : H.IsHermitian) (hP : P.IsHermitian) (t : ℝ) :
    ‖deriv (relativeComparison H' H P) t‖ =
    ‖boxEvolution H' t P - boxEvolution H t P‖ := by
  rw [(relativeComparison_deriv H' H P t).deriv, norm_smul, Complex.norm_I, one_mul,
    CStarRing.norm_mul_mem_unitary _ (relativeUnitary_mem H (H - P) hH (hH.sub hP) t),
    CStarRing.norm_mem_unitary_mul _ (relativeUnitary_mem (H' - P) H' (hH'.sub hP) hH' t),
    norm_sub_rev]

end StationaryStates.Common
