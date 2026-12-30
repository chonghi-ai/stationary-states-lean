import StationaryStates.Common.GaussTilt

/-! The shift of a filtered jump does not change its integration kernel.
This exposes the total evolution time t + s in the finite-region estimate. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator in
theorem boxEvolution_add (H : Obs ι) (t s : ℝ) (A : Obs ι) :
    boxEvolution H (t + s) A = boxEvolution H s (boxEvolution H t A) := by
  let c := Complex.I * (s : ℂ)
  let d := Complex.I * (t : ℂ)
  have hpos := NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left c).smul_right d)
  have hneg := NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left (-d)).smul_right (-c))
  have hcd : Complex.I * ((t + s : ℝ) : ℂ) = c + d := by
    rw [Complex.ofReal_add, mul_add, add_comm]
  rw [boxEvolution, hcd, add_smul, hpos, neg_add_rev, add_smul, hneg,
    boxEvolution, boxEvolution]
  simp only [c, d, Matrix.mul_assoc]

theorem boxAverage_shift (H : Obs ι) (hH : H.IsHermitian)
    (φ : ℝ → ℂ) (hφ : Integrable φ volume) (A : Obs ι) (s : ℝ) :
    Integrable (fun t => φ t • boxEvolution H (t + s) A) volume ∧
      boxEvolution H s (boxAverage H φ A) = ∫ t, φ t • boxEvolution H (t + s) A := by
  let T : Obs ι →ₗ[ℂ] Obs ι :=
    { toFun := boxEvolution H s
      map_add' := by
        intro X Y
        simp only [boxEvolution, mul_add, add_mul]
      map_smul' := by
        intro c X
        simp only [boxEvolution, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul] }
  let U := (T.restrictScalars ℝ).toContinuousLinearMap
  let F := fun t => φ t • boxEvolution H t A
  have hi : Integrable F volume :=
    obs_l2_integrable (boxEvolution_weighted_integrable H hH φ hφ A)
  have hfun : (fun t => φ t • boxEvolution H (t + s) A) = fun t => U (F t) := by
    funext t
    rw [boxEvolution_add H]
    exact (map_smul T (φ t) (boxEvolution H t A)).symm
  rw [hfun]
  constructor
  · exact U.integrable_comp hi
  · rw [boxAverage, obs_integral_eq_l2]
    exact (U.integral_comp_comm hi).symm

theorem boxJump_shift (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (A : Obs ι) (s : ℝ) :
    boxJump β κ s H A = ∫ t, fKernel β κ t • boxEvolution H (t + s) A :=
  (boxAverage_shift H hH _ (fKernel_integrable β κ hκ) A s).2

end StationaryStates.Common
