import StationaryStates.Common.DirichletPieces

/-! A §5. Integrate a pair of jumps at opposite tilts against an
arbitrary integrable kernel. No infinite frequency interchange is needed. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

def dirichletSlice (φ : ℝ → ℂ) (β κ : ℝ) (H S B : Obs ι) (u : ℝ) : Obs ι :=
  φ u • (boxJump (-β) κ u H S * B * boxJump β κ u H S)

def dirichletAverage (φ : ℝ → ℂ) (β κ : ℝ) (H S B : Obs ι) : Obs ι :=
  ∫ u, dirichletSlice φ β κ H S B u

def dirichletWeight (φ : ℝ → ℂ) (β κ ν μ : ℝ) : ℂ :=
  kernelHat φ (ν + μ) * (fHat (-β) κ ν * fHat β κ μ : ℝ)

omit [DecidableEq ι] in
theorem dirichlet_pair_integral (φ : ℝ → ℂ) (hφ : Integrable φ volume)
    (ν μ : ℝ) (A : Obs ι) :
    let f := fun u => (φ u * (jumpMultiplier (-β) κ u ν * jumpMultiplier β κ u μ)) • A
    Integrable f volume ∧ (∫ u, f u) = dirichletWeight φ β κ ν μ • A := by
  let W := ((fHat (-β) κ ν * fHat β κ μ : ℝ) : ℂ)
  have he (u : ℝ) : φ u * (jumpMultiplier (-β) κ u ν * jumpMultiplier β κ u μ) =
      φ u * Complex.exp (Complex.I * (u : ℂ) * ((ν+μ : ℝ) : ℂ)) * W := by
    rw [jumpMultiplier, jumpMultiplier, Complex.ofReal_add, mul_add, Complex.exp_add]
    unfold W
    rw [Complex.ofReal_mul]
    ring
  dsimp only
  simp_rw [he]
  refine ⟨((kernelPhase_integrable φ hφ (ν + μ)).mul_const W).smul_const A, ?_⟩
  rw [integral_smul_const, integral_mul_const]
  rfl

include hκ hH in
theorem dirichlet_average_expansion (φ : ℝ → ℂ) (hφ : Integrable φ volume)
    (S B : Obs ι) :
    Integrable (dirichletSlice φ β κ H S B) volume ∧
    dirichletAverage φ β κ H S B = ∑ p : ι × ι, ∑ q : ι × ι,
      dirichletWeight φ β κ (jumpGap H hH p) (jumpGap H hH q) •
        (jumpPiece H hH S p * B * jumpPiece H hH S q) := by
  let f (p q : ι × ι) (u : ℝ) :=
    (φ u * (jumpMultiplier (-β) κ u (jumpGap H hH p) *
      jumpMultiplier β κ u (jumpGap H hH q))) •
      (jumpPiece H hH S p * B * jumpPiece H hH S q)
  have he : dirichletSlice φ β κ H S B = fun u => ∑ p, ∑ q, f p q u := by
    funext u
    rw [dirichletSlice, boxJump_components (-β) κ hκ H hH, boxJump_components β κ hκ H hH,
      Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    rw [mul_assoc (φ u)]
  have hi (p q) : Integrable (f p q) volume :=
    (dirichlet_pair_integral β κ φ hφ (jumpGap H hH p) (jumpGap H hH q)
      (jumpPiece H hH S p * B * jumpPiece H hH S q)).1
  have hs (p) : Integrable (fun u => ∑ q, f p q u) volume :=
    integrable_finset_sum _ (fun q _ => hi p q)
  rw [dirichletAverage, he, integral_finset_sum _ (fun p _ => hs p)]
  refine ⟨integrable_finset_sum _ (fun p _ => hs p), Finset.sum_congr rfl fun p _ => ?_⟩
  rw [integral_finset_sum _ (fun q _ => hi p q)]
  exact Finset.sum_congr rfl fun q _ =>
    (dirichlet_pair_integral β κ φ hφ (jumpGap H hH p) (jumpGap H hH q)
      (jumpPiece H hH S p * B * jumpPiece H hH S q)).2

end StationaryStates.Common
