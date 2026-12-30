import StationaryStates.Common.FluxSymbol

/-! Equal-tilt pairs and cancellation of the two residual terms in
the drift defect. The central matrix B is arbitrary. -/

noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

def fluxSlice (φ : ℝ → ℂ) (b κ : ℝ) (H S B : Obs ι) (u : ℝ) : Obs ι :=
  φ u • (boxJump b κ u H S * B * boxJump b κ u H S)

include hκ hH in
theorem fluxSlice_integral (φ : ℝ → ℂ) (hφ : Integrable φ volume) (S B : Obs ι) :
    Integrable (fluxSlice φ β κ H S B) volume ∧
    (∫ u, fluxSlice φ β κ H S B u) = ∑ p : ι × ι, ∑ q : ι × ι,
      fluxWeight φ β κ (jumpGap H hH p) (jumpGap H hH q) •
        (jumpPiece H hH S p * B * jumpPiece H hH S q) := by
  let f (p q : ι × ι) (u : ℝ) :=
    (φ u * Complex.exp (Complex.I * (u : ℂ) *
      ((jumpGap H hH p + jumpGap H hH q : ℝ) : ℂ)) *
      ((fHat β κ (jumpGap H hH p) * fHat β κ (jumpGap H hH q) : ℝ) : ℂ)) •
      (jumpPiece H hH S p * B * jumpPiece H hH S q)
  have he : fluxSlice φ β κ H S B = fun u => ∑ p, ∑ q, f p q u := by
    funext u
    rw [fluxSlice, boxJump_components β κ hκ H hH, Finset.sum_mul, Finset.sum_mul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [f]
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
      jumpMultiplier, jumpMultiplier, Complex.ofReal_mul, Complex.ofReal_add,
      mul_add, Complex.exp_add]
    congr 1
    ring
  have hi (p q) : Integrable (f p q) volume :=
    ((kernelPhase_integrable φ hφ (jumpGap H hH p + jumpGap H hH q)).mul_const _).smul_const _
  have hs (p) : Integrable (fun u => ∑ q, f p q u) volume :=
    integrable_finset_sum _ (fun q _ => hi p q)
  rw [he, integral_finset_sum _ (fun p _ => hs p)]
  refine ⟨integrable_finset_sum _ (fun p _ => hs p), Finset.sum_congr rfl fun p _ => ?_⟩
  rw [integral_finset_sum _ (fun q _ => hi p q)]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only [f]
  rw [integral_smul_const, integral_mul_const]
  rfl

include hκ hH in
theorem fluxSlice_cancel (S B : Obs ι) :
    (∫ u, fluxSlice (fun v => star (kKernel β v)) β κ H S B u) =
      ∫ u, fluxSlice (kKernel β) (-β) κ H S B u := by
  rw [(fluxSlice_integral β κ hκ H hH _ (kKernel_star_integrable β) S B).2,
    (fluxSlice_integral (-β) κ hκ H hH _ (kKernel_integrable β) S B).2]
  simp only [fluxWeight_balance]

end StationaryStates.Common
