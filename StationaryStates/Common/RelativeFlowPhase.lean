import StationaryStates.Batch42

/-! Real-time phases, products of phases and their derivatives in the matrix operator norm. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def relativePhase (H : Obs ι) (t : ℝ) : Obs ι :=
  NormedSpace.exp (t • (Complex.I • H))

theorem relativePhase_eq (H : Obs ι) (t : ℝ) :
    relativePhase H t = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
  rw [relativePhase, mul_comm, SemigroupAction.mul_smul, Complex.coe_smul]

theorem relativePhase_evolution (H : Obs ι) (t : ℝ) (A : Obs ι) :
    boxEvolution H t A = relativePhase H t * A * relativePhase H (-t) := by
  rw [relativePhase_eq, relativePhase_eq, Complex.ofReal_neg, mul_neg]
  rfl

theorem relativePhase_unitary (H : Obs ι) (hH : H.IsHermitian) (t : ℝ) :
    relativePhase H t ∈ unitary (Obs ι) := by
  rw [relativePhase_eq]
  exact boxPhase_unitary H hH t

open scoped Matrix.Norms.Operator in
theorem relativePhase_cancel (H : Obs ι) (t : ℝ) :
    relativePhase H (-t) * relativePhase H t = 1 := by
  rw [relativePhase, relativePhase, neg_smul,
    ← NormedSpace.exp_add_of_commute (Commute.refl (t • (Complex.I • H))).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

theorem relativePhase_commute (G A : Obs ι) (hc : Commute G A) (t : ℝ) :
    Commute (relativePhase G t) A :=
  ((hc.smul_left Complex.I).smul_left t).exp_left

def relativeUnitary (H G : Obs ι) (t : ℝ) : Obs ι :=
  relativePhase H t * relativePhase G (-t)

theorem relativeUnitary_zero (H G : Obs ι) : relativeUnitary H G 0 = 1 := by
  simp only [relativeUnitary, relativePhase, neg_zero, zero_smul,
    NormedSpace.exp_zero, Matrix.one_mul]

theorem relativeUnitary_mem (H G : Obs ι) (hH : H.IsHermitian) (hG : G.IsHermitian) (t : ℝ) :
    relativeUnitary H G t ∈ unitary (Obs ι) :=
  (unitary (Obs ι)).mul_mem (relativePhase_unitary H hH t) (relativePhase_unitary G hG (-t))

theorem relativeUnitary_deriv (H G : Obs ι) (t : ℝ) :
    HasDerivAt (relativeUnitary H G)
      (Complex.I • (relativePhase H t * (H - G) * relativePhase G (-t))) t := by
  have hH : HasDerivAt (relativePhase H)
      (relativePhase H t * (Complex.I • H)) t :=
    hasDerivAt_exp_smul_const (Complex.I • H) t
  have hG : HasDerivAt (fun u : ℝ => relativePhase G (-u))
      (-((Complex.I • G) * relativePhase G (-t))) t := by
    have h := (hasDerivAt_exp_smul_const' (Complex.I • G) (-t)).scomp t (hasDerivAt_id' t).neg
    simpa only [relativePhase, Function.comp_def, neg_smul, one_smul] using h
  refine (hH.fun_mul hG).congr_deriv ?_
  rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc _ G, sub_eq_add_neg]

end StationaryStates.Common
