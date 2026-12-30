import StationaryStates.Common.LRJump
import StationaryStates.Common.JumpDeltaTime

/-! The jump-map and X differences from (LR′), in the same physical algebra. -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

def jumpCost (β κ s₀ C v a : ℝ) : ℝ :=
  2 * kernelMass (fKernel β κ) * s₀ * ((C+2) * tiltedMass (fKernel β κ) (a*v))

theorem jumpCost_nonneg (β κ s₀ C v a : ℝ) (hs : 0 ≤ s₀) (hC : 0 < C) :
    0 ≤ jumpCost β κ s₀ C v a := by
  have hm := kernelMass_nonneg (fKernel β κ)
  have ht := tiltedMass_nonneg (fKernel β κ) (a*v)
  unfold jumpCost
  positivity

theorem jumpFactor_cost (β κ s₀ C v a : ℝ) (i : ℕ) :
    2 * kernelMass (fKernel β κ) * s₀ * jumpFactor β κ C v a i =
    jumpCost β κ s₀ C v a * Real.exp (-a*i) := by
  unfold jumpCost jumpFactor
  ring

variable {d q : ℕ} {α : Type} [Fintype α]
    (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)

variable {C μ v a : ℝ} (hq : 1 ≤ q) (hC : 0 < C)
    (hv : 0 < v) (ha : 0 < a) (haμ : a ≤ μ) (hl : FiniteLR Φ C μ v)
    {Y D D' : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (h : D ⊆ D') (g : D' ⊆ Y) (hx : x ∈ D)
    (i : ℕ) (hz : ∀ z ∈ D' \ D, (i : ℝ) ≤ dist z x)

variable (s₀ : ℝ) (hs : SiteSquareBound F s₀)
include hκ hΦ hq hC hv ha haμ hl hz hs

theorem finiteLR_X :
    let S := outerSpin F (g (h hx))
    ‖boxX β κ (outerHam Φ g) S - boxX β κ (outerHam Φ (h.trans g)) S‖ ≤
      jumpCost β κ s₀ C v a * Real.exp (-a * i) := by
  intro S
  rw [← jumpFactor_cost]
  exact boxX_delta_le β κ hκ _ _ (outerHam_hermitian Φ hΦ g)
    (outerHam_hermitian Φ hΦ (h.trans g)) S s₀ (outerSpin_square F hq s₀ hs (g (h hx)))
    _ (a*v) (jumpFactor_nonneg β κ C v a i hC)
    (finiteLR_jump β κ hκ Φ hΦ F hq hC hv ha haμ hl h g hx i hz)

theorem finiteLR_jump_sum (A : LocalObs Y q) :
    let S := outerSpin F (g (h hx))
    ‖(∑ l, jumpAverage β κ hκ (outerHam Φ g) (outerHam_hermitian Φ hΦ g) (S l) A) -
      (∑ l, jumpAverage β κ hκ (outerHam Φ (h.trans g))
        (outerHam_hermitian Φ hΦ (h.trans g)) (S l) A)‖ ≤
      jumpCost β κ s₀ C v a * Real.exp (-a * i) * tiltedMass gaussianKernel (a*v) * ‖A‖ := by
  intro S
  rw [← jumpFactor_cost]
  exact sum_jumpAverage_delta_le β κ hκ _ _ (outerHam_hermitian Φ hΦ g)
    (outerHam_hermitian Φ hΦ (h.trans g)) S s₀ (outerSpin_square F hq s₀ hs (g (h hx)))
    _ (a*v) (jumpFactor_nonneg β κ C v a i hC)
    (finiteLR_jump β κ hκ Φ hΦ F hq hC hv ha haμ hl h g hx i hz) (gaussianKernel_hasTilt _) A

end StationaryStates.Common
