import StationaryStates.Batch52

/-! B v4 L2206–2213. The relative orbit at −t is the difference
path after undoing the larger evolution. The speed is exactly the
norm of the commutator with the Hamiltonian difference. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] (G H A : Obs ι)

def lrRelativeOrbit (s : ℝ) :=
  relativeUnitary G H s * A * relativeUnitary H G s

theorem lrRelativeOrbit_deriv (s : ℝ) :
    let W := G-H
    let T := boxEvolution H (-s) A
    HasDerivAt (lrRelativeOrbit G H A)
      (Complex.I • (relativePhase G s * (W*T-T*W) * relativePhase G (-s))) s := by
  intro W T
  refine (((relativeUnitary_deriv G H s).mul_const A).fun_mul
    (relativeUnitary_deriv H G s)).congr_deriv ?_
  unfold W T
  simp only [relativeUnitary, relativePhase_evolution, neg_neg, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  congr 1
  abel

theorem lrRelativeOrbit_speed (hg : G.IsHermitian) (s : ℝ) :
    let W := G-H
    let T := boxEvolution H (-s) A
    ‖deriv (lrRelativeOrbit G H A) s‖ = ‖W*T-T*W‖ := by
  rw [(lrRelativeOrbit_deriv G H A s).deriv, norm_smul, Complex.norm_I, one_mul,
    CStarRing.norm_mul_mem_unitary _ (relativePhase_unitary G hg (-s)),
    CStarRing.norm_mem_unitary_mul _ (relativePhase_unitary G hg s)]

theorem lrRelativeOrbit_distance (hg : G.IsHermitian) (t : ℝ) :
    ‖lrRelativeOrbit G H A (-t) - lrRelativeOrbit G H A 0‖ =
      ‖boxEvolution G t A - boxEvolution H t A‖ := by
  have h : lrRelativeOrbit G H A (-t) - lrRelativeOrbit G H A 0 =
      relativePhase G (-t) * (boxEvolution H t A - boxEvolution G t A) * relativePhase G t := by
    rw [lrRelativeOrbit, lrRelativeOrbit, relativeUnitary_zero, relativeUnitary_zero,
      Matrix.one_mul, Matrix.mul_one, relativeUnitary, relativeUnitary, neg_neg,
      Matrix.mul_sub, Matrix.sub_mul, relativePhase_evolution, relativePhase_evolution,
      ← Matrix.mul_assoc (relativePhase G (-t)) (relativePhase G t * A), ← Matrix.mul_assoc
        (relativePhase G (-t)) (relativePhase G t), relativePhase_cancel, Matrix.one_mul,
      Matrix.mul_assoc A, relativePhase_cancel, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [h, CStarRing.norm_mul_mem_unitary _ (relativePhase_unitary G hg t),
    CStarRing.norm_mem_unitary_mul _ (relativePhase_unitary G hg (-t)), norm_sub_rev]

theorem lrRelativeOrbit_bound (hg : G.IsHermitian) (B a : ℝ) (hB : 0 ≤ B) (ha : 0 < a)
    (hb : ∀ s : ℝ, let T := boxEvolution H s A
      ‖(G-H)*T-T*(G-H)‖ ≤ B * Real.exp (a * |s|)) (t : ℝ) :
    ‖boxEvolution G t A - boxEvolution H t A‖ ≤ B / a * Real.exp (a * |t|) := by
  have h := path_exp_speed_bound (lrRelativeOrbit G H A)
    (fun u => (lrRelativeOrbit_deriv G H A u).differentiableAt) B a hB ha
    (fun u => by
      rw [lrRelativeOrbit_speed G H A hg]
      simpa only [abs_neg] using hb (-u)) (-t)
  rwa [lrRelativeOrbit_distance G H A hg, abs_neg] at h

end StationaryStates.Common
