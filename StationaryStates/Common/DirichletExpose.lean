import StationaryStates.Common.DirichletStrip
import StationaryStates.Common.UcpInterpolation

/-! A Lemma 5.2. The modular commutator is exposed on the full strip.
The spectral average then gives the exact nonnegative integrand. -/

noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem epN_recover (σ γ : Obs ι) (hγ : γ.PosDef) :
    let N := matrixPower γ (-(1/2)) * σ * matrixPower γ (-(1/2))
    CFC.sqrt γ * N * CFC.sqrt γ = σ := by
  dsimp only
  simp only [← matrixPower_half γ hγ, mul_assoc]
  rw [← matrixPower_add γ hγ, neg_add_cancel, matrixPower_zero γ hγ, mul_one,
    ← mul_assoc, ← matrixPower_add γ hγ, add_neg_cancel, matrixPower_zero γ hγ, one_mul]

theorem epN_kms (σ : Obs ι) (γ : Density ι) (hσ : σ.PosDef) (hγ : γ.mat.PosDef)
    (V : Obs ι) :
    let X := entropyX σ γ.mat
    let N := matrixPower γ.mat (-(1/2)) * σ * matrixPower γ.mat (-(1/2))
    kmsForm γ (V * X - X * V) (V * N - N * V) =
      ∫ s in (-(1/2):ℝ)..1/2, epKernel σ s (V * X - X * V)
        (thermalConj γ.mat (-s) V * X - X * thermalConj γ.mat (-s) V) := by
  dsimp only
  rw [kmsForm, thermalConj_commutator σ γ.mat hγ V, lemma52_expose σ γ.mat hσ hγ V]
  let X := entropyX σ γ.mat
  let T := ((Matrix.traceLinearMap ι ℂ ℂ).comp
    (LinearMap.mulLeft ℂ (V * X - X * V)ᴴ)).toContinuousLinearMap
  have hp := matrixPower_continuous σ hσ
  have hg := matrixPower_continuous γ.mat hγ
  have hc : Continuous (fun s => matrixPower σ (1/2+s) *
      (thermalConj γ.mat (-s) V * X - X * thermalConj γ.mat (-s) V) *
      matrixPower σ (1/2-s)) := by
    unfold thermalConj
    fun_prop
  exact (T.intervalIntegral_comp_comm
    (hc.intervalIntegrable (-(1/2):ℝ) (1/2))).symm


variable [Nonempty ι] (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    {α : Type} [Fintype α] (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian)


include hβ hS in
theorem lemma52 (σ : Density ι) (hσ : σ.mat.PosDef) :
    let γ := (boxGibbs β H hH).mat
    entropyProduction (timePreGen β κ hκ H hH S) σ (entropyX σ.mat γ) =
      ∑ a, ∫ s in (-(1/2):ℝ)..1/2, ∫ u, entropyQ β s u *
        hsSquared (weightedDefect σ.mat γ s (boxJump 0 κ u H (S a))) := by
  intro γ
  let X := entropyX σ.mat γ
  have hX : X.IsHermitian := IsSelfAdjoint.sub
    (cfc_predicate Real.log σ.mat) (cfc_predicate Real.log γ)
  have hγ : γ.PosDef := boxGibbs_faithful β H hH
  rw [entropyProduction_of_hat β κ hκ H hH _
    (entropyQ_integrable hβ (s := 0) (by norm_num)).ofReal
    (entropyQ_hat hβ (by norm_num)) S hS σ X _ hX (epN_recover σ.mat γ hγ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(lemma52_integral β κ hβ hκ H hH (S a) σ hσ).2]
  dsimp only [X, γ]
  simp only [epN_kms σ.mat (boxGibbs β H hH) hσ hγ]
  simp only [boxJump_signal_zero κ hκ H hH,
    thermal_signal β κ hκ H hH]
  exact epStrip_interval σ.mat (jumpGap H hH) (epComm κ H hH (S a) X) hσ hβ _ _

end StationaryStates.Common
