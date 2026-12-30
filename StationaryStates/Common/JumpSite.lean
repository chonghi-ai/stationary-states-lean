import StationaryStates.Common.JumpGenerator
import StationaryStates.Common.GKFlow

/-! The finite-region Lindblad and clock-difference summands with the
Hamiltonian on their own support, embedded in the common outer region. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

theorem gkForm_clock {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : Obs ι →ₗ[ℂ] Obs ι} (hL : GKForm L) {θ : ℝ} (hθ : 0 ≤ θ) :
    GKForm (opExp θ L - LinearMap.id) :=
  gkForm_update (gkForm_cp hL hθ) (gkForm_unital hL θ)

variable {Ω α : Type} [DecidableEq Ω] [Fintype α] {X Y : Finset Ω} {x : Ω}
variable (h : X ⊆ Y) (hx : x ∈ X) (q : ℕ) (β κ : ℝ) (hκ : 0 < κ)
variable (Φ : (Z : Finset Ω) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
variable (F : α → LocalObs {x} q)

theorem outerSiteGen_gk : GKForm (outerSiteGen h hx q β κ hκ Φ hΦ F) := by
  unfold outerSiteGen
  exact timeGen_gk _ _ _ _ _ _

theorem outerSiteClock_gk (θ : ℝ) (hθ : 0 ≤ θ) :
    GKForm (outerSiteClock h hx q β κ hκ Φ hΦ F θ) :=
  gkForm_clock (outerSiteGen_gk h hx q β κ hκ Φ hΦ F) hθ

end StationaryStates.Common
