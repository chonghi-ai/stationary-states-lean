import StationaryStates.Common.LRJumpSum
import StationaryStates.Common.MiddleBall

/-! For the drift term we must use the size of the actual intermediate
support, not the dimension of the common ambient algebra. -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

def driftCost (β κ s₀ C v a : ℝ) : ℝ :=
  (C+2) * tiltedMass (kKernel β) (a*v) * jumpBudget β κ s₀

theorem driftCost_nonneg (β κ s₀ C v a : ℝ) (hs : 0 ≤ s₀) (hC : 0 < C) :
    0 ≤ driftCost β κ s₀ C v a := by
  unfold driftCost
  exact mul_nonneg (mul_nonneg (by positivity) (tiltedMass_nonneg _ _))
    (jumpBudget_nonneg β κ hs)

variable {d q : ℕ} {α : Type} [Fintype α]
    (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)

include hκ hΦ in
theorem local_X_embedded {Y W : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (h : W ⊆ Y) (hx : x ∈ W) :
    regionEmbed h q (boxX β κ (boxHamiltonian W q Φ) (outerSpin F hx)) =
      boxX β κ (outerHam Φ h) (outerSpin F (h hx)) := by
  rw [regionEmbed_boxX h q β κ hκ _ (boxHamiltonian_hermitian W q Φ hΦ)]
  simp only [outerSpin, outerHam, regionEmbed_trans]
  rfl


variable {C μ v a : ℝ} (hq : 1 ≤ q) (hC : 0 < C)
    (hv : 0 < v) (ha : 0 < a) (haμ : a ≤ μ) (hl : FiniteLR Φ C μ v)
    {Y D D' : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (h : D ⊆ D') (g : D' ⊆ Y) (hx : x ∈ D)
    (i : ℕ) (hz : ∀ z ∈ D' \ D, (i : ℝ) ≤ dist z x)

variable (s₀ : ℝ) (hs : SiteSquareBound F s₀)
include hκ hΦ hq hC hv ha haμ hl hs in
theorem middle_average_delta (hk : HasTilt (kKernel β) (a*v))
    {W : Finset (Fin d → ℤ)} (hW : W ⊆ D) (hxW : x ∈ W)
    (hsize : (W.card:ℝ) ≤ (1+(i:ℝ))^d) (j : ℕ)
    (hd : ∀ z ∈ D' \ D, ∀ y ∈ W, (j:ℝ) ≤ dist z y) :
    let X := boxX β κ (outerHam Φ ((hW.trans h).trans g)) (outerSpin F (g (h (hW hxW))))
    ‖boxAverage (outerHam Φ g) (kKernel β) X -
      boxAverage (outerHam Φ (h.trans g)) (kKernel β) X‖ ≤
      driftCost β κ s₀ C v a * (1+(i:ℝ))^d * Real.exp (-a*j) := by
  intro X
  let A := boxX β κ (boxHamiltonian W q Φ) (outerSpin F hxW)
  have ht (t : ℝ) : ‖boxEvolution (outerHam Φ g) t X -
      boxEvolution (outerHam Φ (h.trans g)) t X‖ ≤
      ((C+2)*(W.card:ℝ)*Real.exp (-a*j)) * Real.exp (a*v*|t|) * ‖X‖ := by
    have ht' := finiteLR_tilt Φ hΦ hq hC ha haμ hl ⟨x, hxW⟩ hW h g j hd A t
    dsimp only [A] at ht'
    rw [local_X_embedded β κ hκ Φ hΦ F ((hW.trans h).trans g) hxW] at ht'
    exact ht'
  have hn : ‖X‖ ≤ jumpBudget β κ s₀ :=
    boxX_norm_le β κ hκ _ (outerHam_hermitian Φ hΦ ((hW.trans h).trans g))
      _ _ (outerSpin_square F hq s₀ hs (g (h (hW hxW))))
  have ht0 := tiltedMass_nonneg (kKernel β) (a*v)
  refine (boxAverage_tilt_le _ (kKernel_integrable β) _ _
    (outerHam_hermitian Φ hΦ g) (outerHam_hermitian Φ hΦ (h.trans g)) X
    _ (a*v) (by positivity) (by positivity) hk ht).trans ?_
  have he := Real.exp_pos (-a * j)
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsize (show 0 ≤ C+2 by positivity)) he.le) ht0)
    hn (norm_nonneg X) (by positivity)).trans_eq ?_
  unfold driftCost
  ring

end StationaryStates.Common
