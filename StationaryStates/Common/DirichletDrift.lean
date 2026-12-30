import StationaryStates.Common.DirichletCross

/-! Recover the drift by testing the crossed identity at the unit. The
anticommutator with the positive Gibbs square root is injective, including
in degenerate energy spaces. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

variable [Nonempty ι] (φ : ℝ → ℂ) (hφ : Integrable φ volume)
    (hh : ∀ v : ℝ, kernelHat φ v = (entropySymbol β 0 v : ℂ))

variable {α : Type} [Fintype α] (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian)

omit [Nonempty ι] in
include hS in
theorem timeGen_dirichlet_average (B : Obs ι) :
    timeGen β κ hκ H hH S B =
      (∑ a, dirichletAverage gaussianKernel β κ H (S a) B) -
        (boxK β κ H S)ᴴ * B - B * boxK β κ H S := by
  simp only [timeGen_apply, boxJump_adjoint β κ hκ H hH _ _ (hS _),
    dirichletAverage, dirichletSlice]

include hh hφ hκ in
theorem dirichlet_cross_sum (B : Obs ι) :
    let G := CFC.sqrt (boxGibbs β H hH).mat
    G * (∑ a, dirichletAverage gaussianKernel β κ H (S a) B) * G =
      (∑ a, dirichletAverage φ 0 κ H (S a) (G * B)) * G +
        G * (∑ a, dirichletAverage φ 0 κ H (S a) (B * G)) := by
  intro G
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => dirichlet_cross β κ hκ H hH φ hφ hh (S a) B

include hh hφ hκ hS in
theorem dirichlet_drift :
    let G := CFC.sqrt (boxGibbs β H hH).mat
    (∑ a, dirichletAverage φ 0 κ H (S a) G) = boxK β κ H S * G := by
  intro G
  have he := dirichlet_cross_sum β κ hκ H hH φ hφ hh S 1
  have hz := timeGen_one β κ hκ H hH S
  rw [timeGen_dirichlet_average β κ hκ H hH S hS, mul_one, one_mul, sub_eq_zero,
    sub_eq_iff_eq_add] at hz
  simp only [hz, mul_one, one_mul] at he
  apply gibbs_anticommutator_injective β H hH
  dsimp only [G]
  rw [← he, mul_add, add_mul, ← boxK_balance β κ hκ H hH S, Matrix.mul_assoc, add_comm]

include hh hφ hκ hS in
theorem dirichlet_sandwich (B : Obs ι) :
    let G := CFC.sqrt (boxGibbs β H hH).mat
    (-(G * timeGen β κ hκ H hH S B * G)) =
      ∑ a, (dirichletAverage φ 0 κ H (S a) G * B * G +
        G * B * dirichletAverage φ 0 κ H (S a) G -
        dirichletAverage φ 0 κ H (S a) (G * B) * G -
        G * dirichletAverage φ 0 κ H (S a) (B * G)) := by
  intro G
  rw [timeGen_dirichlet_average β κ hκ H hH S hS, mul_sub, mul_sub, sub_mul, sub_mul,
    dirichlet_cross_sum β κ hκ H hH φ hφ hh S, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    dirichlet_drift β κ hκ H hH φ hφ hh S hS]
  rw [← Matrix.mul_assoc G (boxK β κ H S)ᴴ, ← boxK_balance β κ hκ H hH S]
  simp only [Matrix.mul_assoc]
  abel

end StationaryStates.Common
