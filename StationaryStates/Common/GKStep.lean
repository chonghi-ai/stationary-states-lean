import StationaryStates.Common.GKForm
import StationaryStates.Common.GKProduct

/-! The quadratic correction is the entire remainder of a completely positive step. -/

noncomputable section
namespace StationaryStates.Common

open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {L J : Obs ι →ₗ[ℂ] Obs ι}

/-- This polynomial has linear term L and an explicit quadratic term. -/
def gkStep (L : Obs ι →ₗ[ℂ] Obs ι) (K : Obs ι) (h : ℝ) : Obs ι →ₗ[ℂ] Obs ι :=
  LinearMap.id + h • L + (h * h) • transition K

theorem gkStep_eq (K : Obs ι) (hJK : ∀ A, L A = J A - Kᴴ * A - A * K) (h : ℝ) :
    gkStep L K h = transition (1 - h • K) + h • J := by
  apply LinearMap.ext
  intro X
  change X + h • L X + (h * h) • (Kᴴ * X * K) =
    (1 - h • K)ᴴ * X * (1 - h • K) + h • J X
  rw [hJK, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
  abel

theorem gkStep_cp (K : Obs ι) (hJ : IsCP J) (hJK : ∀ A, L A = J A - Kᴴ * A - A * K)
    {h : ℝ} (hh : 0 ≤ h) : IsCP (gkStep L K h) := by
  rw [gkStep_eq K hJK]
  exact (isCP_transition _).add (hJ.smul hh)

theorem gkStep_pow_apply (L : Obs ι →ₗ[ℂ] Obs ι) (K X : Obs ι) (h : ℝ) (n : ℕ) :
    (gkStep L K h ^ n) X =
      ((1 + h • L.toContinuousLinearMap +
        (h * h) • (transition K).toContinuousLinearMap) ^ n) X := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, ContinuousLinearMap.mul_apply, ih]
    rfl

/-- Iterated quadratic steps converge to the same exponential used in the finite systems. -/
theorem gkStep_limit [Nonempty ι] (L : Obs ι →ₗ[ℂ] Obs ι) (K X : Obs ι) (t : ℝ) :
    Tendsto (fun n : ℕ => (gkStep L K ((n : ℝ)⁻¹ * t) ^ n) X) atTop (𝓝 (opExp t L X)) := by
  have h := ((ContinuousLinearMap.apply ℂ (Obs ι) X).continuous.tendsto _).comp
    (gk_quadratic_product L.toContinuousLinearMap (transition K).toContinuousLinearMap t)
  have he : (t : ℂ) • L.toContinuousLinearMap = t • L.toContinuousLinearMap := by
    ext1 B
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, Complex.coe_smul]
  rw [opExp_l2_apply, he]
  exact h.congr' (Eventually.of_forall fun n => (gkStep_pow_apply L K X _ n).symm)

end StationaryStates.Common
