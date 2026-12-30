import StationaryStates.Common.UcpClockSpectral

/-! B v4 Lemma 8.6 at one site and on an arbitrary finite sum of sites.
Use the exact Lindblad norm bound, without the maximum with 2. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def clockMass (β κ s₀ : ℝ) : ℝ :=
  (1 + 2 * kernelMass (kKernel β)) * jumpBudget β κ s₀

theorem clockMass_nonneg (β κ : ℝ) {s₀ : ℝ} (hs : 0 ≤ s₀) : 0 ≤ clockMass β κ s₀ := by
  have hp := kernelMass_nonneg (kKernel β)
  exact mul_nonneg (by positivity) (jumpBudget_nonneg β κ hs)

def kmsDirichlet {ι : Type} [Fintype ι] [DecidableEq ι] (γ : Density ι)
    (L : Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι) : ℝ := -(kmsForm γ A (L A)).re

theorem kmsDirichlet_sum {ι ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype ξ]
    (γ : Density ι) (L : ξ → Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι) :
    kmsDirichlet γ (∑ i, L i) A = ∑ i, kmsDirichlet γ (L i) A := by
  simp only [kmsDirichlet, kmsForm, LinearMap.sum_apply, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_sum, Complex.re_sum, Finset.sum_neg_distrib]

theorem timeGen_clock_comparison {ι α : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α]
    (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (S : α → Obs ι) (hS : ∀ i, (S i).IsHermitian) (s₀ : ℝ) (hB : ∑ i, ‖S i‖^2 ≤ s₀)
    (θ : ℝ) (A : Obs ι) :
    clockRate (clockMass β κ s₀) θ * kmsDirichlet (boxGibbs β H hH) (timeGen β κ hκ H hH S) A ≤
      kmsDirichlet (boxGibbs β H hH) (clockDiff β κ hκ H hH S θ) A := by
  let L := timeGen β κ hκ H hH S
  obtain ⟨p,hp⟩ := boxKMS_inner β H hH
  rw [kmsDirichlet, kmsDirichlet, mul_neg, neg_le_neg_iff, ← hp, ← hp]
  refine core_clock_comparison p L (opExp θ L) θ _ ?_ ?_
    (real_eigenvalue_bound L (timeGen_norm_le β κ hκ H hH S s₀ hB)) (opExp_eigen θ L) A
  · intro X Y
    rw [hp, hp]
    exact timeGen_kms β κ hκ H hH S hS X Y
  · intro X
    rw [hp]
    exact (Complex.nonpos_iff.mp (timeGen_kms_nonpos β κ hκ H hH S hS X)).1

theorem clockSum_comparison {Ω : Type} [DecidableEq Ω] {Λ I : Finset Ω} (hI : I ⊆ Λ)
    (q : ℕ) [NeZero q] (β κ : ℝ) (hκ : 0 < κ) (H : LocalObs Λ q) (hH : H.IsHermitian)
    {α : ↥I → Type} [∀ x, Fintype (α x)] (F : (x : ↥I) → α x → LocalObs {x.val} q)
    (hF : ∀ x i, (F x i).IsHermitian) (s₀ : ℝ) (hs : 0 ≤ s₀)
    (hB : ∀ x, ∑ i, ‖F x i‖^2 ≤ s₀) (θ : ℝ) (hθ : 0 ≤ θ) (A : LocalObs Λ q) :
    let γ := boxGibbs β H hH
    let a := clockRate (clockMass β κ s₀) θ
    let L := lindbladSum hI q β κ hκ H hH F
    let G := clockSum hI q β κ hκ H hH F θ
    0 ≤ a * kmsDirichlet γ L A ∧ a * kmsDirichlet γ L A ≤ kmsDirichlet γ G A := by
  intro γ a L G
  refine ⟨mul_nonneg (clockRate_nonneg (clockMass_nonneg β κ hs) hθ)
    (neg_nonneg.mpr (Complex.nonpos_iff.mp (lindbladSum_kms_nonpos hI q β κ hκ H hH F hF A)).1), ?_⟩
  unfold L G lindbladSum clockSum
  rw [kmsDirichlet_sum, kmsDirichlet_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  apply timeGen_clock_comparison β κ hκ H hH _ (siteInputs_hermitian hI q F hF x) s₀ _ θ A
  simpa only [siteInputs, regionEmbed_norm _ (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))] using hB x

end StationaryStates.Common
