import StationaryStates.Common.PinskerTraces
import StationaryStates.Common.PinskerYoung

/-! Quantum Pinsker for faithful density matrices and the unnormalized
trace. The proof uses only two finite spectral decompositions. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (σ γ : Density ι) (hσ : σ.mat.PosDef) (hγ : γ.mat.PosDef)

include hσ hγ in
theorem relativeEntropy_variational (X : Obs ι) (t : ℝ) :
    2*t*((σ.mat - γ.mat) * Xᴴ).trace.re ≤ 2 * relativeEntropy σ γ +
      (t^2/3) * ((σ.mat * (X * Xᴴ)).trace.re + 2*(γ.mat * (Xᴴ * X)).trace.re) := by
  let U := hσ.isHermitian.eigenvectorUnitary
  let V := hγ.isHermitian.eigenvectorUnitary
  let x := hσ.isHermitian.eigenvalues
  let y := hγ.isHermitian.eigenvalues
  have hA := box_diagonal σ.mat hσ.isHermitian
  have hB := box_diagonal γ.mat hγ.isHermitian
  have he := pinsker_trace_entropy U V σ.mat γ.mat x y hA hB
    (matrixCfc_basis σ.mat hσ.isHermitian Real.log)
    (matrixCfc_basis γ.mat hγ.isHermitian Real.log)
  rw [Matrix.trace_sub, σ.normalized, γ.normalized, sub_self, Complex.zero_re, sub_zero] at he
  rw [pinsker_trace_diff U V σ.mat γ.mat x y hA hB, relativeEntropy, he,
    pinsker_trace_weight U V σ.mat γ.mat x y hA hB]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    pinsker_complex (hσ.eigenvalues_pos i) (hγ.eigenvalues_pos j)
      (pinskerMix U V 1 i j) (pinskerMix U V X i j) t

theorem pinsker_weight_le_three (X : Obs ι) (hx : ‖X‖ ≤ 1) :
    (σ.mat * (X * Xᴴ)).trace.re + 2*(γ.mat * (Xᴴ * X)).trace.re ≤ 3 := by
  have he := (Complex.re_le_norm _).trans
    ((density_trace_bound σ (X * Xᴴ)).trans (norm_mul_le _ _))
  have hf := (Complex.re_le_norm _).trans
    ((density_trace_bound γ (Xᴴ * X)).trans (norm_mul_le _ _))
  rw [Matrix.l2_opNorm_conjTranspose] at he hf
  have h : ‖X‖*‖X‖ ≤ 1 := mul_le_one₀ hx (norm_nonneg _) hx
  linarith

include hσ hγ in
theorem relativeEntropy_pinsker :
    matrixTraceNorm (σ.mat - γ.mat)^2 ≤ 2 * relativeEntropy σ γ := by
  obtain ⟨X,hX,hx,he⟩ := matrixTraceNorm_dual (σ.mat - γ.mat)
    (σ.positive.isHermitian.sub γ.positive.isHermitian)
  let t := matrixTraceNorm (σ.mat - γ.mat)
  have h := relativeEntropy_variational σ γ hσ hγ X t
  rw [hX.eq, he, Complex.ofReal_re] at h
  have hk := mul_le_mul_of_nonneg_left (pinsker_weight_le_three σ γ X hx)
    (show 0 ≤ t^2/3 by positivity)
  rw [hX.eq] at hk
  change t^2 ≤ _
  change 2*t*t ≤ _ at h
  linarith

include hσ hγ in
theorem relativeEntropy_nonneg : 0 ≤ relativeEntropy σ γ := by
  linarith [relativeEntropy_pinsker σ γ hσ hγ, sq_nonneg (matrixTraceNorm (σ.mat - γ.mat))]

end StationaryStates.Common
