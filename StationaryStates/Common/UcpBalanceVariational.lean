import StationaryStates.Common.UcpBalanceLog
import StationaryStates.Common.UcpSurprisalLift
import StationaryStates.Common.DpiLift
import StationaryStates.Common.PinskerBound
import StationaryStates.Common.UcpPredual

/-! Two one-sided entropy comparisons with a common test in a subregion. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def densityLogMean (ρ : Density ι) : ℝ := (ρ.mat * cfc Real.log ρ.mat).trace.re

theorem balance_trace_shift (ρ : Density ι) (t : ℝ) (B : Obs ι) :
    (ρ.mat * (t • (1 : Obs ι) + B)).trace.re = t + (ρ.mat * B).trace.re := by
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,trace_add,trace_smul,
    ρ.normalized,Complex.real_smul,mul_one,Complex.add_re,Complex.ofReal_re]

theorem balance_log_upper (ρ : Density ι) (hρ : ρ.mat.PosDef) (P : Obs ι)
    (hle : ρ.mat ≤ P) : densityLogMean ρ ≤ (ρ.mat * cfc Real.log P).trace.re := by
  have hp := (Complex.nonneg_iff.mp
    (posSemidef_trace_product ρ.positive (surprisal_nonneg hρ hle))).1
  rw [entropyX,Matrix.mul_sub,trace_sub,Complex.sub_re] at hp
  exact sub_nonneg.mp hp

variable {S : Type} [DecidableEq S] {q : ℕ} [NeZero q] {D Y : Finset S} (h : D ⊆ Y)
    (ρ σ : Density (Config Y q))

theorem balance_marginal_upper (hρ : ρ.mat.PosDef) :
    let B := cfc Real.log (balanceRef (restrictState h ρ))
    densityLogMean ρ ≤ Real.log (Fintype.card (Config (Y \ D) q) : ℝ) +
      (ρ.mat * regionEmbed h q B).trace.re := by

  let n := (Fintype.card (Config (Y \ D) q) : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have hm := lift_posSemidef h _ (Matrix.le_iff.mp (balanceRef_window (restrictState h ρ)).1)
  rw [map_sub] at hm
  have hu := balance_log_upper ρ hρ _
    ((surprisal_partialTrace_le h ρ).trans (smul_le_smul_of_nonneg_left
      (Matrix.le_iff.mpr hm) hn.le))
  rw [cfcLog_embed_smul _ _ (balanceRef_posDef _) _ hn,balance_trace_shift] at hu
  exact hu

theorem balance_marginal_lower (hσ : σ.mat.PosDef) :
    let B := cfc Real.log (balanceRef (restrictState h ρ))
    (σ.mat * regionEmbed h q B).trace.re ≤ densityLogMean σ +
      Real.log (Fintype.card (Config (Y \ D) q) : ℝ) + Real.log 2 := by
  intro B
  obtain ⟨τ,Z,hZ,h2,hτ,ht⟩ := balanceRef_normalize_log (restrictState h ρ)
  have hp := relativeEntropy_nonneg σ (dpiLift h τ) hσ (dpiLift_posDef h τ hτ)
  rw [relativeEntropy,entropyX,Matrix.mul_sub,trace_sub,Complex.sub_re,
    dpiLift_log _ _ hτ,Real.log_inv,ht,map_add,← Complex.coe_smul (-Real.log Z),map_smul,map_one,
    Complex.coe_smul,balance_trace_shift,balance_trace_shift] at hp
  unfold B densityLogMean
  linarith only [hp,Real.log_le_log hZ h2]

end StationaryStates.Common
