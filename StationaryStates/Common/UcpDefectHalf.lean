import StationaryStates.Common.UcpDefectTrace
import StationaryStates.Common.UcpDefectGaussian
import StationaryStates.Common.OrbitHalfAdjoint

/-! Derive the half-time trace estimate from the two oppositely shifted
quarter-time Hilbert–Schmidt tests, with the factor 2 independent of dimension. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem defect_half_of_quarter (β κ r : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (H : Obs ι) (hH : H.IsHermitian) (S : Obs ι) (hS : S.IsHermitian)
    (σ : Density ι) (C : ℝ)
    (hb : ∀ δ, |δ| = β →
      let B := ∫ u, fKernel δ 1 (u-r) • boxJump 0 κ u H S
      let γ := (boxGibbs β H hH).mat
      hsNorm (thermalConj γ (1/4) B * CFC.sqrt σ.mat -
        CFC.sqrt σ.mat * thermalConj γ (-(1/4)) B) ≤ C) :
    matrixTraceNorm (boxAverage H (defectKernel β κ r) S * σ.mat -
      σ.mat * boxAverage H (defectKernel (-β) κ r) S) ≤ 2*C := by
  let γ := (boxGibbs β H hH).mat
  let F := boxAverage H (defectKernel 0 κ r) S
  have hγ : γ.PosDef := boxGibbs_faithful β H hH
  have hp := hb β (abs_of_pos hβ)
  have hm := hb (-β) ((abs_neg β).trans (abs_of_pos hβ))
  have ht (s) : (∫ u, fKernel (4*β*s) 1 (u-r) • boxJump 0 κ u H S) =
      thermalConj γ s F := thermalConj_defect_average β κ r s hκ H hH S
  have ht₁ := ht (1/4)
  have ht₂ := ht (-(1/4))
  rw [show 4*β*(1/4) = β by ring] at ht₁
  rw [show 4*β* -(1/4) = -β by ring] at ht₂
  dsimp only at hp hm
  rw [ht₁,← thermalConj_add γ hγ,← thermalConj_add γ hγ,neg_add_cancel,thermalConj_zero γ hγ,
    show (1:ℝ)/4+1/4=1/2 by norm_num] at hp
  rw [ht₂,← thermalConj_add γ hγ,← thermalConj_add γ hγ,add_neg_cancel,thermalConj_zero γ hγ,
    show (-(1/4):ℝ)+ -(1/4) = -(1/2) by norm_num] at hm
  have he (s) : thermalConj γ s F = boxAverage H (defectKernel (2*β*s) κ r) S :=
    thermalConj_defectKernel β κ r s hκ H hH S
  rw [he,show 2*β*(1/2) = β by ring] at hp
  rw [he,show 2*β* -(1/2) = -β by ring] at hm
  rw [two_mul]
  exact (hsNorm_half_defect σ _ _ F (boxAverage_defect_adjoint β κ r hκ H hH S hS)).trans
    (add_le_add hp hm)

end StationaryStates.Common
