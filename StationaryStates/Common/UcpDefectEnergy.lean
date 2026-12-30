import StationaryStates.Common.UcpDefectWeight
import StationaryStates.Common.UcpDefectGaussian

/-! One summand of the entropy-production integral. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (σ γ : Obs ι) (V : ℝ → Obs ι)

def defectEnergy : ℝ :=
  ∫ s in (-(1/2):ℝ)..1/2, ∫ u, entropyQ β s u * hsSquared (weightedDefect σ γ s (V u))

theorem defectEnergy_nonneg (hβ : 0 < β) : 0 ≤ defectEnergy β σ γ V := by
  rw [defectEnergy,intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2),
    integral_Ioc_eq_integral_Ioo]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact integral_nonneg fun u =>
    mul_nonneg (entropyQ_pos hβ (abs_lt.mpr hs) u).le (hsSquared_nonneg _)

theorem defectEnergy_single_le {α : Type} [Fintype α] (W : α → ℝ → Obs ι)
    (hβ : 0 < β) (a : α) :
    defectEnergy β σ γ (W a) ≤ ∑ b, defectEnergy β σ γ (W b) :=
  Finset.single_le_sum (fun b _ => defectEnergy_nonneg β σ γ (W b) hβ) (Finset.mem_univ a)

theorem defectEnergy_bound (hβ : 0 < β) (hσ : σ.PosDef) (hγ : γ.PosDef)
    (φ : ℝ → ℂ) (hf : FiniteDefectWeight β φ)
    (hV : Integrable (fun u => φ u • V u) volume)
    (hi : ∀ s : ℝ, |s| < 1/2 →
      Integrable (fun u => entropyQ β s u * hsSquared (weightedDefect σ γ s (V u))) volume)
    (ho : IntervalIntegrable
      (fun s => ∫ u, entropyQ β s u * hsSquared (weightedDefect σ γ s (V u)))
        volume (-(1/2)) (1/2)) :
    let B := ∫ u, φ u • V u
    hsNorm (thermalConj γ (1/4) B * CFC.sqrt σ - CFC.sqrt σ * thermalConj γ (-(1/4)) B) ≤
      defectWeightCost β φ * Real.sqrt (defectEnergy β σ γ V) :=
  modular_defect_bound σ γ hσ hγ (entropyQ β) φ V hV
    (fun _ hs => entropyQ_pos hβ hs) (entropyCost β φ) hf.outer
    (hf.inner.mono fun _ hi => ⟨hi, le_rfl⟩) hi ho

end StationaryStates.Common
