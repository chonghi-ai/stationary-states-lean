import StationaryStates.Batch41

/-! The constants in A §2 and B §3, independent of the support and outer volumes. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.L2Operator

def kernelMass (φ : ℝ → ℂ) : ℝ := ∫ t : ℝ, ‖φ t‖

def jumpBudget (β κ s₀ : ℝ) : ℝ := kernelMass (fKernel β κ) ^ 2 * s₀

def samplerBound (β κ s₀ : ℝ) : ℝ :=
  max ((1 + 2 * kernelMass (kKernel β)) * jumpBudget β κ s₀) 2

def SiteSquareBound {d q : ℕ} {α : Type} [Fintype α]
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (s₀ : ℝ) : Prop :=
  ∀ x, ∑ a, ‖F x a‖ ^ 2 ≤ s₀

theorem kernelMass_nonneg (φ : ℝ → ℂ) : 0 ≤ kernelMass φ :=
  integral_nonneg (fun t => norm_nonneg (φ t))

theorem jumpBudget_eq (β κ s₀ : ℝ) (hκ : 0 < κ) :
    jumpBudget β κ s₀ = Real.exp (κ ^ 2 * β ^ 2 / 32) ^ 2 * s₀ := by
  rw [jumpBudget, kernelMass, fKernel_integral_norm β κ hκ]

theorem jumpBudget_nonneg (β κ : ℝ) {s₀ : ℝ} (hs : 0 ≤ s₀) :
    0 ≤ jumpBudget β κ s₀ := mul_nonneg (sq_nonneg _) hs

theorem samplerBound_ge_two (β κ s₀ : ℝ) : 2 ≤ samplerBound β κ s₀ := le_max_right _ _

theorem SiteSquareBound.nonneg {d q : ℕ} {α : Type} [Fintype α]
    {F : (x : Fin d → ℤ) → α → LocalObs {x} q} {s₀ : ℝ}
    (h : SiteSquareBound F s₀) : 0 ≤ s₀ :=
  (Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans (h 0)

end StationaryStates.Common
