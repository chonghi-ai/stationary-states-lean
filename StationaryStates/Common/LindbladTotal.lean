import StationaryStates.Common.SumBalance
import StationaryStates.Common.SiteSums
import StationaryStates.Common.SumGibbs

/-! Sum the time-integral generators on the same finite box. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped MatrixOrder ComplexOrder

variable {Ω : Type} [DecidableEq Ω] {Λ I : Finset Ω} (hI : I ⊆ Λ) (q : ℕ)
variable (β κ : ℝ) (hκ : 0 < κ) (H : LocalObs Λ q) (hH : H.IsHermitian)
variable {α : ↥I → Type} [∀ x, Fintype (α x)]
variable (F : (x : ↥I) → α x → LocalObs {x.val} q)

theorem lindbladSum_dual :
    IsTraceDual (lindbladSum hI q β κ hκ H hH F) (lindbladPreSum hI q β κ hκ H hH F) :=
  sumMap_dual (fun x => timeGen β κ hκ H hH (siteInputs hI q F x))
    (fun x => timePreGen β κ hκ H hH (siteInputs hI q F x))
    (fun x => timeGen_dual β κ hκ H hH (siteInputs hI q F x))

theorem lindbladSum_one : lindbladSum hI q β κ hκ H hH F 1 = 0 :=
  sumMap_kill (fun x => timeGen β κ hκ H hH (siteInputs hI q F x)) 1
    (fun x => timeGen_one β κ hκ H hH (siteInputs hI q F x))

variable [NeZero q] (hF : ∀ x a, (F x a).IsHermitian)
include hF

theorem lindbladPreSum_stationary :
    lindbladPreSum hI q β κ hκ H hH F (boxGibbs β H hH).mat = 0 :=
  sumMap_kill (fun x => timePreGen β κ hκ H hH (siteInputs hI q F x)) (boxGibbs β H hH).mat
    (fun x => timePreGen_stationary β κ hκ H hH (siteInputs hI q F x) (siteInputs_hermitian hI q F hF x))

theorem lindbladPreSum_sandwich (X : LocalObs Λ q) :
    let Q := CFC.sqrt (boxGibbs β H hH).mat
    lindbladPreSum hI q β κ hκ H hH F (Q * X * Q) = Q * lindbladSum hI q β κ hκ H hH F X * Q :=
  sumMap_sandwich (fun x => timeGen β κ hκ H hH (siteInputs hI q F x))
    (fun x => timePreGen β κ hκ H hH (siteInputs hI q F x))
    (CFC.sqrt (boxGibbs β H hH).mat)
    (fun x => timePreGen_sandwich β κ hκ H hH (siteInputs hI q F x) (siteInputs_hermitian hI q F hF x)) X

theorem lindbladSum_kms :
    IsKMSAdjoint (boxGibbs β H hH) (lindbladSum hI q β κ hκ H hH F) (lindbladSum hI q β κ hκ H hH F) :=
  sumMap_kms (fun x => timeGen β κ hκ H hH (siteInputs hI q F x)) (boxGibbs β H hH)
    (fun x => timeGen_kms β κ hκ H hH (siteInputs hI q F x) (siteInputs_hermitian hI q F hF x))

theorem lindbladSum_kms_nonpos (A : LocalObs Λ q) :
    kmsForm (boxGibbs β H hH) A (lindbladSum hI q β κ hκ H hH F A) ≤ 0 :=
  sumMap_nonpos (fun x => timeGen β κ hκ H hH (siteInputs hI q F x)) (boxGibbs β H hH)
    (fun x => timeGen_kms_nonpos β κ hκ H hH (siteInputs hI q F x)
      (siteInputs_hermitian hI q F hF x)) A

theorem lindbladSum_flow (s : ℝ) :
    let γ := (boxGibbs β H hH).mat
    let T := opExp s (lindbladSum hI q β κ hκ H hH F)
    let U := opExp s (lindbladPreSum hI q β κ hκ H hH F)
    IsTraceDual T U ∧ T 1 = 1 ∧ U γ = γ ∧
    ∀ A, (γ * T A).trace = (γ * A).trace :=
  opExp_gibbs s _ _ _ (lindbladSum_dual hI q β κ hκ H hH F)
    (lindbladSum_one hI q β κ hκ H hH F) (lindbladPreSum_stationary hI q β κ hκ H hH F hF)

end StationaryStates.Common
