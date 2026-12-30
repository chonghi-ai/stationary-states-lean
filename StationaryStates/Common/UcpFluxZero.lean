import StationaryStates.Common.UcpFluxSite
import StationaryStates.Common.OrbitPredualNorm

/-! Vanishing from nonnegative tests and a zero trace. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

theorem flux_zero_of_tests (A : Obs ι) (ha : A.IsHermitian) (ht : A.trace = 0)
    (hp : ∀ Y : Obs ι, Y.PosSemidef → 0 ≤ (Y * A).trace.re) : A = 0 := by
  have hle : A ≤ ‖A‖ • (1 : Obs ι) := by
    letI : CStarAlgebra (Obs ι) := {}
    have hself : IsSelfAdjoint A := ha
    simpa only [Algebra.algebraMap_eq_smul_one] using (IsSelfAdjoint.le_algebraMap_norm_self (a := A) hself)
  have hh := hp _ (sub_nonneg.mpr hle).posSemidef
  rw [sub_mul,Matrix.smul_mul,one_mul,trace_sub,trace_smul,ht,smul_zero,
    Complex.sub_re,Complex.zero_re] at hh
  have hsq : hsSquared A = 0 := by
    refine le_antisymm ?_ (hsSquared_nonneg A)
    rw [hsSquared,ha.eq]
    linarith
  have hz : hsVector A = 0 := norm_eq_zero.mp
    (sq_eq_zero_iff.mp ((hsVector_norm_sq A).trans hsq))
  ext i j : 2
  exact congrArg (fun v : EuclideanSpace ℂ (ι × ι) => v (j,i)) hz

theorem timePreGen_zero_of_tests (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (S : α → Obs ι) (ρ : Density ι)
    (hp : ∀ Y : Obs ι, Y.PosSemidef → 0 ≤ (Y * timePreGen β κ hκ H hH S ρ.mat).trace.re) :
    timePreGen β κ hκ H hH S ρ.mat = 0 := by
  have hdual := timeGen_dual β κ hκ H hH S
  refine flux_zero_of_tests _ ((timeGen_gk β κ hκ H hH S).predual_hermitian hdual ρ) ?_ hp
  simpa only [mul_one,timeGen_one,mul_zero,trace_zero] using hdual ρ.mat 1

end StationaryStates.Common
