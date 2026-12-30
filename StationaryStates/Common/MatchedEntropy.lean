import StationaryStates.Common.OrbitVolume
import StationaryStates.Common.UcpBalanceVariational
import StationaryStates.Common.PinskerSingular

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem pinsker_semidefinite (σ γ : Density ι) (hγ : γ.mat.PosDef) :
    matrixTraceNorm (σ.mat - γ.mat)^2 ≤ 2 * relativeEntropy σ γ := by
  obtain ⟨X,hX,hx,he⟩ := matrixTraceNorm_dual (σ.mat - γ.mat)
    (σ.positive.isHermitian.sub γ.positive.isHermitian)
  let t := matrixTraceNorm (σ.mat - γ.mat)
  have h := relativeEntropy_variational_semidefinite σ γ hγ X t
  rw [hX.eq,he,Complex.ofReal_re] at h
  have hk := mul_le_mul_of_nonneg_left (pinsker_weight_le_three σ γ X hx)
    (show 0 ≤ t^2/3 by positivity)
  rw [hX.eq] at hk
  change t^2 ≤ _
  change 2*t*t ≤ _ at h
  linarith

variable [Nonempty ι]

theorem densityLogMean_nonpos (ρ : Density ι) : densityLogMean ρ ≤ 0 := by
  have ha : IsSelfAdjoint ρ.mat := ρ.positive.nonneg.isSelfAdjoint
  have hlog : ContinuousOn Real.log (spectrum ℝ ρ.mat) :=
    ρ.mat.finite_real_spectrum.continuousOn _
  have hw : (0:ℝ) • (1 : Obs ι) ≤ ρ.mat := by rw [zero_smul];exact ρ.positive.nonneg
  have hn : 0 ≤ -cfc Real.log ρ.mat := by
    rw [← cfc_neg]
    refine cfc_nonneg fun x hx => ?_
    exact neg_nonneg.mpr (Real.log_nonpos (density_spectrum_window ρ hw hx).1
      (density_spectrum_window ρ hw hx).2)
  have hz := (Complex.nonneg_iff.mp
    (posSemidef_trace_product ρ.positive (Matrix.nonneg_iff_posSemidef.mp hn))).1
  rwa [Matrix.mul_neg,trace_neg,Complex.neg_re,neg_nonneg] at hz

theorem entropy_initial_upper (ρ γ : Density ι) {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hl : -Real.log c ≤ b) (hw : c • (1 : Obs ι) ≤ γ.mat) : relativeEntropy ρ γ ≤ b := by
  have hg := (density_log_window γ hc hb hl hw).2.1
  have hp := (Complex.nonneg_iff.mp (posSemidef_trace_product ρ.positive
    (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hg)))).1
  rw [sub_neg_eq_add,balance_trace_shift] at hp
  rw [relativeEntropy,entropyX,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  have hn := densityLogMean_nonpos ρ
  unfold densityLogMean at hn
  linarith

end StationaryStates.Common
