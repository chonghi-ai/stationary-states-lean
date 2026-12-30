import StationaryStates.Common.PinskerBound

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem relativeEntropy_difference (σ ρ γ : Density ι) :
    relativeEntropy σ γ - relativeEntropy ρ γ -
      ((σ.mat-ρ.mat) * entropyX ρ.mat γ.mat).trace.re = relativeEntropy σ ρ := by
  simp only [relativeEntropy,entropyX,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
  ring

theorem relativeEntropy_remainder (σ ρ γ : Density ι)
    (hσ : σ.mat.PosDef) (hρ : ρ.mat.PosDef) (a : ℝ) :
    |a*(relativeEntropy σ γ - relativeEntropy ρ γ) -
      ((a • (σ.mat-ρ.mat)) * entropyX ρ.mat γ.mat).trace.re| ≤
    |((a • (σ.mat-ρ.mat)) * (entropyX σ.mat γ.mat - entropyX ρ.mat γ.mat)).trace.re| := by
  have h := relativeEntropy_nonneg σ ρ hσ hρ
  have g := relativeEntropy_nonneg ρ σ hρ hσ
  have he : ((σ.mat - ρ.mat) * (entropyX σ.mat γ.mat - entropyX ρ.mat γ.mat)).trace.re =
      relativeEntropy σ ρ + relativeEntropy ρ σ := by
    simp only [relativeEntropy,entropyX,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
    ring
  simp only [Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  rw [← mul_sub,relativeEntropy_difference σ ρ γ,he,abs_mul,abs_mul,abs_of_nonneg h,
    abs_of_nonneg (add_nonneg h g)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right g) (abs_nonneg _)

end StationaryStates.Common
