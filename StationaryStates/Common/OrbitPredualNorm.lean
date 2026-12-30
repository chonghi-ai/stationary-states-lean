import StationaryStates.Common.TraceDuality
import StationaryStates.Common.UcpPredual

/-! A uniform observable test bound controls the trace norm of the
predual generator at any finite density. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {L P : Obs ι →ₗ[ℂ] Obs ι}

theorem GKForm.adjoint (h : GKForm L) (A : Obs ι) : (L A)ᴴ = L Aᴴ := by
  obtain ⟨_,J,K,hJ,he⟩ := h
  rw [he,he,conjTranspose_sub,conjTranspose_sub,hJ.adjoint,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_conjTranspose,sub_right_comm]

theorem GKForm.predual_hermitian (h : GKForm L) (hd : IsTraceDual L P)
    (ρ : Density ι) : (P ρ.mat).IsHermitian := by
  apply eq_of_trace_tests
  intro A
  have he := congrArg star (hd ρ.mat Aᴴ)
  rw [← Matrix.trace_conjTranspose, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h.adjoint,
    Matrix.conjTranspose_conjTranspose, ρ.positive.isHermitian.eq,
    Matrix.trace_mul_comm A, Matrix.trace_mul_comm (L A), ← hd] at he
  exact he

theorem GKForm.predual_bound (h : GKForm L) (hd : IsTraceDual L P) (ρ : Density ι)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ B, ‖(ρ.mat * L B).trace‖ ≤ ε * ‖B‖) :
    matrixTraceNorm (P ρ.mat) ≤ ε := by
  obtain ⟨X,_,hx,he⟩ := matrixTraceNorm_dual _ (h.predual_hermitian hd ρ)
  have hw := (hb X).trans (mul_le_of_le_one_right hε hx)
  rwa [← hd,he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (matrixTraceNorm_nonneg _)] at hw

end StationaryStates.Common
