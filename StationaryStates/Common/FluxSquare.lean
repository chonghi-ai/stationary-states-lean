import StationaryStates.Common.FluxSymbol
import StationaryStates.Common.TiltFlow

/-! B Lemma 4.2(b). The drift K expressed directly as the sum of
the k-weighted real-time jump squares. -/

noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

open scoped Matrix.Norms.Operator in
include hH in
theorem flux_evolution (u : ℝ) (A : Obs ι) :
    boxEvolution H u A = (basisChange
      (⟨_, boxPhase_unitary H hH u⟩ : unitary (Obs ι))).symm A := by
  rw [boxEvolution, basisChange_symm_apply]
  dsimp only
  rw [← Matrix.star_eq_conjTranspose, NormedSpace.star_exp, star_smul,
    Matrix.star_eq_conjTranspose, hH.eq, Complex.star_def, map_mul, Complex.conj_I,
    Complex.conj_ofReal, neg_mul]

include hH in
theorem flux_evolution_square (u : ℝ) (A : Obs ι) :
    boxEvolution H u ((boxJump β κ 0 H A)ᴴ * boxJump β κ 0 H A) =
      (boxJump β κ u H A)ᴴ * boxJump β κ u H A := by
  have he : boxEvolution H u (boxJump β κ 0 H A) = boxJump β κ u H A := by
    rw [boxJump, ← boxEvolution_add, zero_add]
    rfl
  rw [flux_evolution H hH, map_mul, basisChange_symm_adjoint, ← flux_evolution H hH, he]

def fluxSquare (β κ : ℝ) (H A : Obs ι) (u : ℝ) :=
  kKernel β u • ((boxJump β κ u H A)ᴴ * boxJump β κ u H A)

include hH in
theorem fluxSquare_integrable (A : Obs ι) :
    Integrable (fluxSquare β κ H A) volume := by
  have hi := boxEvolution_weighted_integrable H hH _ (kKernel_integrable β)
    ((boxJump β κ 0 H A)ᴴ * boxJump β κ 0 H A)
  simp only [flux_evolution_square β κ H hH] at hi
  exact hi

include hH in
theorem boxK_fluxSquare {α : Type} [Fintype α] (S : α → Obs ι) :
    boxK β κ H S = ∑ a, ∫ u, fluxSquare β κ H (S a) u := by
  rw [boxK, boxAverage, boxX, ← integral_finset_sum _
    (fun a _ => fluxSquare_integrable β κ H hH (S a))]
  simp only [boxEvolution_sum, Finset.smul_sum, flux_evolution_square β κ H hH, fluxSquare]

end StationaryStates.Common
