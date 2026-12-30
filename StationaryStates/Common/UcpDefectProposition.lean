import StationaryStates.Common.UcpDefectEnergy
import StationaryStates.Common.UcpDefectHalf
import StationaryStates.Common.DirichletExpose

/-! A, Proposition 5.3. The measurable-test inequality and the dimension-free
trace estimate use the actual predual and its entropy production. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (H : Obs ι) (hH : H.IsHermitian) (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian)
    (σ : Density ι) (hσ : σ.mat.PosDef)

include hβ hS hσ

theorem timeEntropy_nonneg :
    0 ≤ entropyProduction (timePreGen β κ hκ H hH S) σ
      (entropyX σ.mat (boxGibbs β H hH).mat) := by
  rw [lemma52 β κ hβ hκ H hH S hS σ hσ]
  exact Finset.sum_nonneg fun a _ => defectEnergy_nonneg β σ.mat (boxGibbs β H hH).mat
    (fun u => boxJump 0 κ u H (S a)) hβ

theorem proposition53 (a : α) (φ : ℝ → ℂ) (hm : Measurable φ) (hf : FiniteDefectWeight β φ) :
    let B := ∫ u, φ u • boxJump 0 κ u H (S a)
    let γ := (boxGibbs β H hH).mat
    hsNorm (thermalConj γ (1/4) B * CFC.sqrt σ.mat -
      CFC.sqrt σ.mat * thermalConj γ (-(1/4)) B) ≤
      defectWeightCost β φ * Real.sqrt
        (entropyProduction (timePreGen β κ hκ H hH S) σ (entropyX σ.mat γ)) := by
  intro B γ
  let V := fun b u => boxJump 0 κ u H (S b)
  have hw := defectEnergy_bound β σ.mat γ (V a) hβ hσ (boxGibbs_faithful β H hH)
    φ hf (entropy_average_integrable κ H hH (S a) φ (hf.integrable hβ hm))
    (fun _ hs => lemma52_inner β κ hβ hκ H hH (S a) σ hσ hs)
    (lemma52_outer β κ hβ hκ H hH (S a) σ hσ)
  have hsum : defectEnergy β σ.mat γ (V a) ≤
      entropyProduction (timePreGen β κ hκ H hH S) σ (entropyX σ.mat γ) :=
    (defectEnergy_single_le β σ.mat γ V hβ a).trans_eq
      (lemma52 β κ hβ hκ H hH S hS σ hσ).symm
  exact hw.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _))

theorem proposition53_half (a : α) (r : ℝ) :
    matrixTraceNorm (boxAverage H (defectKernel β κ r) (S a) * σ.mat -
      σ.mat * boxAverage H (defectKernel (-β) κ r) (S a)) ≤
      2 * defectConstant β r * Real.sqrt
        (entropyProduction (timePreGen β κ hκ H hH S) σ
          (entropyX σ.mat (boxGibbs β H hH).mat)) := by
  rw [mul_assoc]
  apply defect_half_of_quarter β κ r hβ hκ H hH (S a) (hS a) σ
  intro δ hδ
  obtain ⟨hf,hw⟩ := shiftedGaussian_weight β δ r hβ hδ
  exact (proposition53 β κ hβ hκ H hH S hS σ hσ a _ (shiftedGaussian_measurable δ r) hf).trans
    (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _))

end StationaryStates.Common
