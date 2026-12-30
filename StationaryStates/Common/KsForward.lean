import StationaryStates.Common.KsCylinder

noncomputable section
namespace StationaryStates.Common
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable (J : ℝ) (r : ℝ → ℝ) (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ)

/-- Only the five rates are needed. No global boundedness assumption. -/
theorem ksRateBound :
    ∃ M : ℝ, 0 < M ∧ ∀ x η, |r (isingDelta J x η)| ≤ M := by
  let E : Finset ℝ := {-8*J, -4*J, 0, 4*J, 8*J}
  have hp : 0 ≤ ∑ z ∈ E, |r z| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨1 + ∑ z ∈ E, |r z|, by linarith, fun x η => ?_⟩
  exact (Finset.single_le_sum (f := fun z => |r z|) (fun _ _ => abs_nonneg _)
    (show isingDelta J x η ∈ E from isingDelta_values J x η)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem ksUpdate_bound {M : ℝ} (hm : 0 < M)
    (hr : ∀ x η, |r (isingDelta J x η)| ≤ M) (x : Fin 2 → ℤ) :
    ‖ksUpdate J r Y f x‖ ≤ 2*M*‖f‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun σ => ?_)
  dsimp only [ksUpdate]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (hr x _) ((norm_sub_le _ _).trans
    (add_le_add (norm_le_pi_norm f _) (norm_le_pi_norm f _))) (norm_nonneg _) hm.le).trans ?_
  exact le_of_eq (by ring)

def ksRhs (μ : SpinMeasure) : ℂ :=
  ∑ x ∈ Y, ksAverage μ (ksPatch Y x) (ksUpdate J r Y f x)

/-- The cylinder forward equations require only right derivatives. -/
def KsForward (μ : SpinMeasure) (v : ℝ → SpinMeasure) : Prop :=
  v 0 = μ ∧ ∀ Z g, ContinuousOn (fun t => ksAverage (v t) Z g) (Set.Ici (0:ℝ)) ∧
    ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun u => ksAverage (v u) Z g)
      (ksRhs J r Z g (v t)) (Set.Ici t) t

theorem ksChoose_step (k n : ℕ) :
    ((k + 1 + n).choose n : ℝ) * ((k:ℝ) + 1) =
    ((k + (n+1)).choose (n+1) : ℝ) * ((n:ℝ) + 1) := by
  have h := Nat.choose_mul_succ_eq (k+n) n
  rw [show k + n + 1 - n = k + 1 by omega] at h
  rw [show k + 1 + n = k + n + 1 by omega, ← Nat.add_assoc]
  exact_mod_cast h.symm.trans ((Nat.mul_comm _ _).trans (Nat.add_one_mul_choose_eq (k+n) n))

end StationaryStates.Common
