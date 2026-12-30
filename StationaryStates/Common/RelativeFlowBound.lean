import StationaryStates.Common.RelativeFlowCompare
import StationaryStates.Common.RelativeFlowBarrier

/-! A finite-time variation inequality without commutativity of the Hamiltonian terms.
The parts H' - P and H - P need only commute with the input observable A. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem relativeUnitary_intertwine_left (H G A : Obs ι) (hc : Commute G A) (t : ℝ) :
    relativeUnitary G H t * boxEvolution H t A = A * relativeUnitary G H t := by
  rw [relativeUnitary, relativePhase_evolution, ← Matrix.mul_assoc _ _ (relativePhase H (-t)),
    ← Matrix.mul_assoc _ _ A, Matrix.mul_assoc _ (relativePhase H (-t)) (relativePhase H t),
    relativePhase_cancel, Matrix.mul_one, (relativePhase_commute G A hc t).eq,
    Matrix.mul_assoc]

theorem relativeUnitary_intertwine_right (H G A : Obs ι) (hc : Commute G A) (t : ℝ) :
    boxEvolution H t A * relativeUnitary H G t = relativeUnitary H G t * A := by
  rw [relativeUnitary, relativePhase_evolution, Matrix.mul_assoc _ (relativePhase H (-t)),
    ← Matrix.mul_assoc (relativePhase H (-t)), relativePhase_cancel, Matrix.one_mul,
    Matrix.mul_assoc _ A, Matrix.mul_assoc _ (relativePhase G (-t)),
    (relativePhase_commute G A hc (-t)).eq]

theorem relativeComparison_commutator (H' H P A : Obs ι)
    (hc' : Commute (H' - P) A) (hc : Commute (H - P) A) (t : ℝ) :
    relativeUnitary (H' - P) H' t *
      (boxEvolution H' t A - boxEvolution H t A) * relativeUnitary H (H - P) t =
    A * (relativeComparison H' H P t - 1) - (relativeComparison H' H P t - 1) * A := by
  rw [Matrix.mul_sub, Matrix.sub_mul, relativeUnitary_intertwine_left H' _ A hc' t,
    Matrix.mul_assoc _ (boxEvolution H t A), relativeUnitary_intertwine_right H _ A hc t,
    Matrix.mul_assoc A, ← Matrix.mul_assoc _ _ A, relativeComparison,
    Matrix.mul_sub A, Matrix.sub_mul _ _ A, Matrix.mul_one, Matrix.one_mul, sub_sub_sub_cancel_right]

theorem relativeComparison_action_bound (H' H P A : Obs ι) (hH' : H'.IsHermitian)
    (hH : H.IsHermitian) (hP : P.IsHermitian) (hc' : Commute (H' - P) A)
    (hc : Commute (H - P) A) (t : ℝ) :
    ‖boxEvolution H' t A - boxEvolution H t A‖ ≤ 2 * ‖A‖ * ‖relativeComparison H' H P t - 1‖ := by
  rw [← CStarRing.norm_mem_unitary_mul _
        (relativeUnitary_mem (H' - P) H' (hH'.sub hP) hH' t),
    ← CStarRing.norm_mul_mem_unitary _
        (relativeUnitary_mem H (H - P) hH (hH.sub hP) t),
    relativeComparison_commutator H' H P A hc' hc t]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_)
  ring

theorem relative_flow_bound (H' H P A : Obs ι) (hH' : H'.IsHermitian)
    (hH : H.IsHermitian) (hP : P.IsHermitian)
    (hc' : Commute (H' - P) A) (hc : Commute (H - P) A)
    (B v : ℝ) (hB : 0 ≤ B) (hv : 0 < v)
    (hb : ∀ t : ℝ, ‖boxEvolution H' t P - boxEvolution H t P‖ ≤ B * Real.exp (v * |t|))
    (t : ℝ) :
    ‖boxEvolution H' t A - boxEvolution H t A‖ ≤
      2 * ‖A‖ * (B / v) * Real.exp (v * |t|) := by
  have hcomp := path_exp_speed_bound (relativeComparison H' H P)
    (fun u => (relativeComparison_deriv H' H P u).differentiableAt) B v hB hv
    (fun u => (relativeComparison_speed H' H P hH' hH hP u).trans_le (hb u)) t
  rw [relativeComparison_zero] at hcomp
  refine (relativeComparison_action_bound H' H P A hH' hH hP hc' hc t).trans ?_
  rw [mul_assoc (2 * ‖A‖)]
  exact mul_le_mul_of_nonneg_left hcomp (by positivity)

end StationaryStates.Common
