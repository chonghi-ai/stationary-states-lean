import StationaryStates.Common.SumBalance
import StationaryStates.Common.SiteSums
import StationaryStates.Common.SumGibbs

/-! Sum the single-site clock differences before exponentiating the total. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped MatrixOrder ComplexOrder

variable {Ω : Type} [DecidableEq Ω] {Λ I : Finset Ω} (hI : I ⊆ Λ) (q : ℕ)
variable (β κ : ℝ) (hκ : 0 < κ) (H : LocalObs Λ q) (hH : H.IsHermitian)
variable {α : ↥I → Type} [∀ x, Fintype (α x)]
variable (F : (x : ↥I) → α x → LocalObs {x.val} q) (θ : ℝ)

theorem clockSum_dual :
    IsTraceDual (clockSum hI q β κ hκ H hH F θ) (clockPreSum hI q β κ hκ H hH F θ) :=
  sumMap_dual (fun x => clockDiff β κ hκ H hH (siteInputs hI q F x) θ)
    (fun x => clockPreDiff β κ hκ H hH (siteInputs hI q F x) θ)
    (fun x => clockDiff_dual β κ hκ H hH (siteInputs hI q F x) θ)

theorem clockSum_one : clockSum hI q β κ hκ H hH F θ 1 = 0 :=
  sumMap_kill (fun x => clockDiff β κ hκ H hH (siteInputs hI q F x) θ) 1
    (fun x => clockDiff_one β κ hκ H hH (siteInputs hI q F x) θ)

variable [NeZero q] (hF : ∀ x a, (F x a).IsHermitian)
include hF

theorem clockPreSum_stationary :
    clockPreSum hI q β κ hκ H hH F θ (boxGibbs β H hH).mat = 0 :=
  sumMap_kill (fun x => clockPreDiff β κ hκ H hH (siteInputs hI q F x) θ) (boxGibbs β H hH).mat
    (fun x => clockPreDiff_stationary β κ hκ H hH (siteInputs hI q F x) θ (siteInputs_hermitian hI q F hF x))

theorem clockPreSum_sandwich (X : LocalObs Λ q) :
    let Q := CFC.sqrt (boxGibbs β H hH).mat
    clockPreSum hI q β κ hκ H hH F θ (Q * X * Q) = Q * clockSum hI q β κ hκ H hH F θ X * Q :=
  sumMap_sandwich (fun x => clockDiff β κ hκ H hH (siteInputs hI q F x) θ)
    (fun x => clockPreDiff β κ hκ H hH (siteInputs hI q F x) θ)
    (CFC.sqrt (boxGibbs β H hH).mat)
    (fun x => clockPreDiff_sandwich β κ hκ H hH (siteInputs hI q F x) θ (siteInputs_hermitian hI q F hF x)) X

theorem clockSum_kms :
    IsKMSAdjoint (boxGibbs β H hH) (clockSum hI q β κ hκ H hH F θ) (clockSum hI q β κ hκ H hH F θ) :=
  sumMap_kms (fun x => clockDiff β κ hκ H hH (siteInputs hI q F x) θ) (boxGibbs β H hH)
    (fun x => clockDiff_kms β κ hκ H hH (siteInputs hI q F x) θ (siteInputs_hermitian hI q F hF x))

theorem clockSum_kms_nonpos (hθ : 0 ≤ θ) (A : LocalObs Λ q) :
    kmsForm (boxGibbs β H hH) A (clockSum hI q β κ hκ H hH F θ A) ≤ 0 :=
  sumMap_nonpos (fun x => clockDiff β κ hκ H hH (siteInputs hI q F x) θ) (boxGibbs β H hH)
    (fun x => clockDiff_kms_nonpos β κ hκ H hH (siteInputs hI q F x) θ
      (siteInputs_hermitian hI q F hF x) hθ) A

theorem clockSum_flow (s : ℝ) :
    let γ := (boxGibbs β H hH).mat
    let T := opExp s (clockSum hI q β κ hκ H hH F θ)
    let U := opExp s (clockPreSum hI q β κ hκ H hH F θ)
    IsTraceDual T U ∧ T 1 = 1 ∧ U γ = γ ∧
    ∀ A, (γ * T A).trace = (γ * A).trace :=
  opExp_gibbs s _ _ _ (clockSum_dual hI q β κ hκ H hH F θ)
    (clockSum_one hI q β κ hκ H hH F θ) (clockPreSum_stationary hI q β κ hκ H hH F θ hF)

end StationaryStates.Common
