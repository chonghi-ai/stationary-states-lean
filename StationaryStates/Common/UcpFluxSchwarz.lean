import StationaryStates.Common.UcpDefectFubini
import StationaryStates.Common.UcpDefectProposition

/-! B Lemma 4.2(a). Integrability and the absolute half-defect estimate,
including an empty finite index set. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

include hβ hκ in
theorem halfDifference_weight (A : Obs ι) (hA : A.IsHermitian)
    (ρ : Density ι) (hρ : ρ.mat.PosDef)
    (φ : ℝ → ℂ) (hm : Measurable φ) (hf : FiniteDefectWeight β φ) :
    let d := fun u => ‖φ u‖ * hsNorm (halfDifference ρ (boxJump β κ u H A))
    Integrable d volume ∧
      (∫ u, d u) ≤ (1/2) * entropyKappa β φ *
        Real.sqrt (defectEnergy β ρ.mat (boxGibbs β H hH).mat (fun u => boxJump 0 κ u H A)) := by
  have hw := defect_fubini β ρ.mat (boxGibbs β H hH).mat (fun u => boxJump 0 κ u H A)
    φ hβ hρ (boxGibbs_faithful β H hH) (boxJump_continuous 0 κ hκ H hH A) hm hf
    (fun _ hs => lemma52_inner β κ hβ hκ H hH A ρ hρ hs)
    (lemma52_outer β κ hβ hκ H hH A ρ hρ)
  simpa only [halfDifference,thermalConj_boxJump β κ hκ H hH,
    show 4*β*(1/4) = β by ring,show 4*β* -(1/4) = -β by ring,
    boxJump_adjoint β κ hκ H hH _ A hA] using hw

include hβ in
theorem lemma42a (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian)
    (ρ : Density ι) (hρ : ρ.mat.PosDef)
    (φ : ℝ → ℂ) (hm : Measurable φ) (hf : FiniteDefectWeight β φ) :
    (∑ a, ∫ u, ‖φ u‖ * hsNorm (halfDifference ρ (boxJump β κ u H (S a)))) ≤
      (1/2) * Real.sqrt (Fintype.card α : ℝ) * entropyKappa β φ *
        Real.sqrt (entropyProduction (timePreGen β κ hκ H hH S) ρ
          (entropyX ρ.mat (boxGibbs β H hH).mat)) := by
  let E := fun a => defectEnergy β ρ.mat (boxGibbs β H hH).mat (fun u => boxJump 0 κ u H (S a))
  have he : ∀ a, 0 ≤ E a := fun a => defectEnergy_nonneg β ρ.mat (boxGibbs β H hH).mat
    (fun u => boxJump 0 κ u H (S a)) hβ
  have hs : (∑ a, Real.sqrt (E a)) ≤
      Real.sqrt (Fintype.card α : ℝ) * Real.sqrt (∑ a, E a) := by
    simpa using Real.sum_sqrt_mul_sqrt_le (f := fun _ => 1) Finset.univ (fun _ => zero_le_one) he
  have hp : (∑ a, E a) = entropyProduction (timePreGen β κ hκ H hH S) ρ
      (entropyX ρ.mat (boxGibbs β H hH).mat) := (lemma52 β κ hβ hκ H hH S hS ρ hρ).symm
  refine (Finset.sum_le_sum (fun a _ =>
    (halfDifference_weight β κ hβ hκ H hH (S a) (hS a) ρ hρ φ hm hf).2)).trans ?_
  rw [← Finset.mul_sum,← hp]
  refine (mul_le_mul_of_nonneg_left hs (show 0 ≤ 1/2 * entropyKappa β φ by
    unfold entropyKappa; positivity)).trans_eq ?_
  ring

end StationaryStates.Common
