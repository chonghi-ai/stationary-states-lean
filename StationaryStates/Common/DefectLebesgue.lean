import StationaryStates.Common.UcpFluxSchwarz

/-! A 5.3 and B 4.2(a). Completed Lebesgue measurability suffices.
The cost hypothesis always means integrability, never a totalized finite integral. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {β : ℝ} {φ ψ : ℝ → ℂ}

theorem FiniteDefectWeight.congr_ae (hf : FiniteDefectWeight β φ)
    (he : φ =ᵐ[volume] ψ) : FiniteDefectWeight β ψ := by
  have hp : ∀ᵐ p ∂((volume.restrict (Set.Ioo (-(1/2):ℝ) (1/2))).prod (volume : Measure ℝ)),
      φ p.2 = ψ p.2 := Measure.quasiMeasurePreserving_snd.ae_eq he
  refine Integrable.congr hf ?_
  filter_upwards [hp] with p h
  simp only [h]

theorem entropyKappa_congr_ae (β : ℝ) (he : φ =ᵐ[volume] ψ) :
    entropyKappa β φ = entropyKappa β ψ := by
  have h : entropyCost β φ = entropyCost β ψ := by
    funext s
    apply integral_congr_ae
    filter_upwards [he] with u hu
    simp only [hu]
  rw [entropyKappa,entropyKappa,h]

theorem defectWeightCost_congr_ae (β : ℝ) (he : φ =ᵐ[volume] ψ) :
    defectWeightCost β φ = defectWeightCost β ψ := by
  rw [defectWeightCost_eq,defectWeightCost_eq,entropyKappa_congr_ae β he]

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (H : Obs ι) (hH : H.IsHermitian) (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian)
    (σ : Density ι) (hσ : σ.mat.PosDef)

include hβ hS hσ

theorem proposition53_ae (a : α) (φ : ℝ → ℂ)
    (hm : AEMeasurable φ volume) (hf : FiniteDefectWeight β φ) :
    let B := ∫ u, φ u • boxJump 0 κ u H (S a)
    let γ := (boxGibbs β H hH).mat
    hsNorm (thermalConj γ (1/4) B * CFC.sqrt σ.mat -
      CFC.sqrt σ.mat * thermalConj γ (-(1/4)) B) ≤
      defectWeightCost β φ * Real.sqrt
        (entropyProduction (timePreGen β κ hκ H hH S) σ (entropyX σ.mat γ)) := by
  have eq : (∫ u, φ u • boxJump 0 κ u H (S a)) =
      ∫ u, hm.mk φ u • boxJump 0 κ u H (S a) := by
    apply integral_congr_ae
    filter_upwards [hm.ae_eq_mk] with u hu
    simp only [hu]
  rw [eq,defectWeightCost_congr_ae β hm.ae_eq_mk]
  exact proposition53 β κ hβ hκ H hH S hS σ hσ a _ hm.measurable_mk (hf.congr_ae hm.ae_eq_mk)

theorem lemma42a_ae (φ : ℝ → ℂ) (hm : AEMeasurable φ volume) (hf : FiniteDefectWeight β φ) :
    (∑ a, ∫ u, ‖φ u‖ * hsNorm (halfDifference σ (boxJump β κ u H (S a)))) ≤
      (1/2) * Real.sqrt (Fintype.card α : ℝ) * entropyKappa β φ *
        Real.sqrt (entropyProduction (timePreGen β κ hκ H hH S) σ
          (entropyX σ.mat (boxGibbs β H hH).mat)) := by
  rw [entropyKappa_congr_ae β hm.ae_eq_mk]
  refine le_trans ?_ (lemma42a β κ hβ hκ H hH S hS σ hσ _ hm.measurable_mk
    (hf.congr_ae hm.ae_eq_mk))
  apply le_of_eq
  refine Finset.sum_congr rfl (fun a _ => integral_congr_ae ?_)
  filter_upwards [hm.ae_eq_mk] with u hu
  simp only [hu]

end StationaryStates.Common
