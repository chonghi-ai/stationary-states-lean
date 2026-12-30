import StationaryStates.Common.ActualSystems
import StationaryStates.Common.SystemContracts
import StationaryStates.Common.JumpSite

/-! Discharge all six contraction requirements for both actual samplers. -/
noncomputable section
namespace StationaryStates.Common

variable {d : ℕ} {α : Type} [Fintype α] (q : ℕ) (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)

theorem lindbladSystem_gk (Y D : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    GKForm (lindbladSystem q β κ hκ Φ hΦ F Y D x) := by
  unfold lindbladSystem
  split
  · exact outerSiteGen_gk _ _ _ _ _ _ _ _ _
  · exact gkForm_zero _

theorem clockSystem_gk (θ : ℝ) (hθ : 0 ≤ θ) (Y D : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    GKForm (clockSystem q β κ hκ Φ hΦ F θ Y D x) := by
  unfold clockSystem
  split
  · exact outerSiteClock_gk _ _ _ _ _ _ _ _ _ θ hθ
  · exact gkForm_zero _

theorem lindbladSystem_contracts (N m : ℕ) (Y S : Finset (Fin d → ℤ)) (t : ℝ) :
    ComparisonContracts (lindbladSystem q β κ hκ Φ hΦ F) N m Y S t :=
  system_gk_contracts (lindbladSystem_gk q β κ hκ Φ hΦ F) N m Y S t

theorem clockSystem_contracts (θ : ℝ) (hθ : 0 ≤ θ)
    (N m : ℕ) (Y S : Finset (Fin d → ℤ)) (t : ℝ) :
    ComparisonContracts (clockSystem q β κ hκ Φ hΦ F θ) N m Y S t :=
  system_gk_contracts (clockSystem_gk q β κ hκ Φ hΦ F θ hθ) N m Y S t

end StationaryStates.Common
