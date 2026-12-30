import StationaryStates.Common.DirichletLemma
import StationaryStates.Common.EntropyConvolution

/-! A Lemma 5.1 specialized to the actual convolution q₀. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable [Nonempty ι] (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    {α : Type} [Fintype α] (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian)

omit [Fintype α] in
include hβ hκ hS in
theorem lemma51_integrable (a : α) (A B : Obs ι) :
    let V := fun u => boxJump 0 κ u H (S a)
    let γ := boxGibbs β H hH
    Integrable (fun u => (entropyQ β 0 u : ℂ) *
      kmsForm γ (V u * A - A * V u) (V u * B - B * V u)) volume :=
  (dirichlet_trace_average κ hκ H hH _
    (entropyQ_integrable hβ (s := 0) (by norm_num)).ofReal (S a) (hS a) _ A B).1

include hβ hS in
theorem lemma51 (A B : Obs ι) :
    let V := fun a u => boxJump 0 κ u H (S a)
    let γ := boxGibbs β H hH
    (-kmsForm γ A (timeGen β κ hκ H hH S B)) =
      ∑ a, ∫ u, (entropyQ β 0 u : ℂ) *
        kmsForm γ (V a u * A - A * V a u) (V a u * B - B * V a u) :=
  lemma51_of_hat β κ hκ H hH _ (entropyQ_integrable hβ (s := 0) (by norm_num)).ofReal
    (entropyQ_hat hβ (by norm_num)) S hS A B

end StationaryStates.Common
