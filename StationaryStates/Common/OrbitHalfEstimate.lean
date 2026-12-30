import StationaryStates.Common.OrbitHalfAdjoint
import StationaryStates.Common.DirichletBase
import StationaryStates.Common.UcpEntropy

/-! Explicit finite-dimensional premise from A, Proposition 5.3, and
its implication for a scalar test on arbitrary observables. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {α : Type} [Fintype α]

def boxEntropyProduction (β κ : ℝ) (H : Obs ι) (hH : H.IsHermitian)
    (S : α → Obs ι) (σ : Density ι) : ℝ :=
  entropyProduction (boxPreGen β κ H hH S) σ (entropyX σ.mat (boxGibbs β H hH).mat)

def BoxHalfEstimate (β κ : ℝ) (H : Obs ι) (hH : H.IsHermitian) (S : α → Obs ι) : Prop :=
  ∀ σ : Density ι, σ.mat.PosDef → ∀ (a : α) (r : ℝ),
    matrixTraceNorm (boxAverage H (defectKernel β κ r) (S a) * σ.mat -
      σ.mat * boxAverage H (defectKernel (-β) κ r) (S a)) ≤
    2 * defectConstant β r * Real.sqrt (boxEntropyProduction β κ H hH S σ)

theorem BoxHalfEstimate.trace_test {β κ : ℝ} {H : Obs ι} {hH : H.IsHermitian}
    {S : α → Obs ι} (he : BoxHalfEstimate β κ H hH S)
    (hκ : 0 < κ) (σ : Density ι) (hσ : σ.mat.PosDef) (a : α) (hs : (S a).IsHermitian)
    (r : ℝ) (B : Obs ι) :
    ‖(σ.mat * (B * boxAverage H (defectKernel β κ r) (S a) -
      boxAverage H (defectKernel (-β) κ r) (S a) * B)).trace‖ ≤
    2 * defectConstant β r * Real.sqrt (boxEntropyProduction β κ H hH S σ) * ‖B‖ := by
  let V := boxAverage H (defectKernel β κ r) (S a)
  let W := boxAverage H (defectKernel (-β) κ r) (S a)
  have hadj : Vᴴ = W := boxAverage_defect_adjoint β κ r hκ H hH (S a) hs
  have hskew : (V * σ.mat - σ.mat * W)ᴴ = -(V * σ.mat - σ.mat * W) := by
    rw [← hadj, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      σ.positive.isHermitian.eq, Matrix.conjTranspose_conjTranspose, neg_sub]
  have h := (matrixTraceNorm_pair_skew _ hskew B).trans
    (mul_le_mul_of_nonneg_right (he σ hσ a r) (norm_nonneg _))
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc V, Matrix.trace_mul_comm V,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.trace_sub, ← Matrix.mul_sub] at h
  exact h

end StationaryStates.Common
