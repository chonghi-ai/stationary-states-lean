import StationaryStates.Common.UcpFluxProposition
import StationaryStates.Common.UcpDefectTrace

/-! B Corollary 6.3. A positive test I-X obtained from a norming
Hermitian contraction gives the factor two for any traceless input. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α]

theorem flux_trace_norm (A : Obs ι) (ha : A.IsHermitian) (ht : A.trace = 0)
    (ρ : Density ι) (c : ℝ) (hc : 0 ≤ c)
    (hp : ∀ Y : Obs ι, Y.PosSemidef →
      -(c * hsNorm (Y * CFC.sqrt ρ.mat)) ≤ (Y * A).trace.re) :
    matrixTraceNorm A ≤ 2 * c := by
  obtain ⟨X,hX,hx,he⟩ := matrixTraceNorm_dual A ha
  have hle : X ≤ 1 := by
    letI : CStarAlgebra (Obs ι) := {}
    have hself : IsSelfAdjoint X := hX
    have hl := IsSelfAdjoint.le_algebraMap_norm_self (a := X) hself
    rw [Algebra.algebraMap_eq_smul_one] at hl
    exact hl.trans ((smul_le_smul_of_nonneg_right hx (zero_le_one' (Obs ι))).trans_eq
      (one_smul ℝ _))
  have hy := hp (1-X) (sub_nonneg.mpr hle).posSemidef
  rw [sub_mul _ _ A,one_mul,trace_sub,ht,Matrix.trace_mul_comm X,he,
    zero_sub,Complex.neg_re,Complex.ofReal_re,neg_le_neg_iff] at hy
  have hn : ‖(1 : Obs ι)-X‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add norm_one.le hx).trans_eq (by norm_num))
  exact hy.trans ((mul_le_mul_of_nonneg_left ((hsNorm_sqrt_density ρ _).trans hn) hc).trans_eq
    (mul_comm _ _))

theorem timePreGen_trace_norm (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (H : Obs ι) (hH : H.IsHermitian) (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian)
    (ρ : Density ι) (hρ : ρ.mat.PosDef) :
    matrixTraceNorm (timePreGen β κ hκ H hH S ρ.mat) ≤
      2 * fluxConstant β κ S * Real.sqrt (entropyProduction (timePreGen β κ hκ H hH S) ρ
        (entropyX ρ.mat (boxGibbs β H hH).mat)) := by
  have hd := timeGen_dual β κ hκ H hH S
  rw [mul_assoc]
  refine flux_trace_norm _ ((timeGen_gk β κ hκ H hH S).predual_hermitian hd ρ) ?_
    ρ _ (mul_nonneg (fluxConstant_nonneg _ _ _) (Real.sqrt_nonneg _)) ?_
  · simpa only [mul_one,timeGen_one,mul_zero,trace_zero] using hd ρ.mat 1
  · intro Y hy
    rw [mul_right_comm]
    exact (proposition44 β κ hβ hκ H hH S hS ρ hρ Y hy).1

end StationaryStates.Common
