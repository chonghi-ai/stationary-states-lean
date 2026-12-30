import StationaryStates.Common.JumpFourier

/-! Original-frame coefficients built from the two time integrals.
The basis identities do not require self-adjointness of the input family. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Average the input first, then evolve it for time s. -/
def boxJump (β κ s : ℝ) (H A : Obs ι) : Obs ι :=
  boxEvolution H s (boxAverage H (fKernel β κ) A)

def boxX (β κ : ℝ) (H : Obs ι) (S : α → Obs ι) : Obs ι :=
  ∑ a, (boxJump β κ 0 H (S a))ᴴ * boxJump β κ 0 H (S a)

def boxR (β κ : ℝ) (H : Obs ι) (S : α → Obs ι) : Obs ι :=
  boxAverage H gaussianKernel (boxX β κ H S)

theorem boxJump_integrable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (A : Obs ι) :
    Integrable (fun t => fKernel β κ t • boxEvolution H t A) volume :=
  boxEvolution_weighted_integrable H hH _ (fKernel_integrable β κ hκ) A

theorem boxR_integrable (β κ : ℝ) (H : Obs ι) (hH : H.IsHermitian) (S : α → Obs ι) :
    Integrable (fun t => gaussianKernel t • boxEvolution H t (boxX β κ H S)) volume :=
  boxEvolution_weighted_integrable H hH _ gaussianKernel_integrable _

/-- For any diagonalizing frame, the outer evolution contributes the positive phase. -/
theorem boxJump_basis (β κ : ℝ) (hκ : 0 < κ) (s : ℝ) (H : Obs ι) (hH : H.IsHermitian)
    (E : ι → ℝ) (U : unitary (Obs ι)) (hd : basisChange U H = diagonal (fun i => (E i : ℂ)))
    (A : Obs ι) :
    basisChange U (boxJump β κ s H A) = energyJump β κ s E (basisChange U A) := by
  apply Matrix.ext
  intro i j
  rw [boxJump, boxEvolution_entry H E U hd,
    boxAverage_basis H hH E U hd _ (fKernel_integrable β κ hκ)]
  simp only [energyJump, energyFilter, Matrix.of_apply, fKernel_fourier β κ hκ,
    jumpMultiplier, mul_assoc]

/-- The same coordinate change is applied to every input before forming X. -/
theorem boxX_basis (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (E : ι → ℝ) (U : unitary (Obs ι)) (hd : basisChange U H = diagonal (fun i => (E i : ℂ)))
    (S : α → Obs ι) :
    basisChange U (boxX β κ H S) = energyX β κ E (fun a => basisChange U (S a)) := by
  simp only [boxX, map_sum, map_mul, basisChange_adjoint, boxJump_basis β κ hκ 0 H hH E U hd,
    energyX]

/-- Average the complete matrix X with the standard Gaussian. -/
theorem boxR_basis (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (E : ι → ℝ) (U : unitary (Obs ι)) (hd : basisChange U H = diagonal (fun i => (E i : ℂ)))
    (S : α → Obs ι) :
    basisChange U (boxR β κ H S) = energyR β κ E (fun a => basisChange U (S a)) := by
  rw [boxR, boxAverage_gaussian H hH E U hd, boxX_basis β κ hκ H hH E U hd, energyR]

end StationaryStates.Common
