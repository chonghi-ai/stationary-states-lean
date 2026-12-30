import StationaryStates.Common.DirichletTrace

/-! A Lemma 5.1 for any L¹ representative of the prescribed Fourier
symbol. The identity applies to non-Hermitian test observables as well. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

variable [Nonempty ι] (φ : ℝ → ℂ) (hφ : Integrable φ volume)
    (hh : ∀ v : ℝ, kernelHat φ v = (entropySymbol β 0 v : ℂ))

variable {α : Type} [Fintype α] (S : α → Obs ι) (hS : ∀ a, (S a).IsHermitian)

include hh hφ hS in
theorem lemma51_of_hat (A B : Obs ι) :
    let V := fun a u => boxJump 0 κ u H (S a)
    let γ := boxGibbs β H hH
    (-kmsForm γ A (timeGen β κ hκ H hH S B)) =
      ∑ a, ∫ u, φ u * kmsForm γ (V a u * A - A * V a u) (V a u * B - B * V a u) := by
  intro V γ
  let G := CFC.sqrt γ.mat
  change -(Aᴴ * (G * timeGen β κ hκ H hH S B * G)).trace = _
  rw [← Matrix.trace_neg, ← mul_neg, dirichlet_sandwich β κ hκ H hH φ hφ hh S hS,
    Finset.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun a _ =>
    (dirichlet_trace_average κ hκ H hH φ hφ (S a) (hS a) γ A B).2.symm

include hh hφ hS in
theorem entropyProduction_of_hat (σ : Density ι) (X N : Obs ι) (hX : X.IsHermitian)
    (hN : CFC.sqrt (boxGibbs β H hH).mat * N * CFC.sqrt (boxGibbs β H hH).mat = σ.mat) :
    let V := fun a u => boxJump 0 κ u H (S a)
    let γ := boxGibbs β H hH
    entropyProduction (timePreGen β κ hκ H hH S) σ X =
      ∑ a, (∫ u, φ u * kmsForm γ (V a u * X - X * V a u) (V a u * N - N * V a u)).re := by
  rw [entropyProduction_kms _ _ _ _ (timePreGen_sandwich β κ hκ H hH S hS) X hX N hN,
    ← Complex.neg_re, lemma51_of_hat β κ hκ H hH φ hφ hh S hS, Complex.re_sum]

end StationaryStates.Common
