import StationaryStates.Common.UcpFluxLoss
import StationaryStates.Common.UcpFluxZero
import StationaryStates.Common.GaussianKappa

/-! B Proposition 4.4 and Corollary 4.5. Both bounds use the same
real trace functional on the original finite-box predual. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian)
    (ρ : Density ι) (hρ : ρ.mat.PosDef)

include hβ hS hρ

theorem proposition44 (Y : Obs ι) (hy : Y.PosSemidef) :
    -(fluxConstant β κ S * hsNorm (Y * CFC.sqrt ρ.mat) *
      Real.sqrt (entropyProduction (timePreGen β κ hκ H hH S) ρ
        (entropyX ρ.mat (boxGibbs β H hH).mat))) ≤
      (Y * timePreGen β κ hκ H hH S ρ.mat).trace.re ∧
    -(2 * ‖boxK β κ H S‖ * hsNorm (Y * CFC.sqrt ρ.mat)) ≤
      (Y * timePreGen β κ hκ H hH S ρ.mat).trace.re := by
  obtain ⟨hw,_,hk⟩ := lemma42c β hβ
  exact ⟨flux_loss_of_cost β κ hβ hκ H hH S hS ρ hρ hw hk Y hy,
    flux_drift_lower β κ hκ H hH S ρ Y hy⟩

theorem corollary45
    (he : entropyProduction (timePreGen β κ hκ H hH S) ρ
      (entropyX ρ.mat (boxGibbs β H hH).mat) = 0) :
    timePreGen β κ hκ H hH S ρ.mat = 0 := by
  refine timePreGen_zero_of_tests β κ hκ H hH S ρ fun Y hy => ?_
  simpa only [he,Real.sqrt_zero,mul_zero,neg_zero] using
    (proposition44 β κ hβ hκ H hH S hS ρ hρ Y hy).1

end StationaryStates.Common
