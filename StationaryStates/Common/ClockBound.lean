import StationaryStates.Common.SamplerBudget

/-! Clock differences have norm at most two on the actual outer algebra.
This estimate is independent of the size or norms of the jump family. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

theorem gk_clock_opNorm_le_two {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : Obs ι →ₗ[ℂ] Obs ι} (hL : GKForm L) {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖(opExp θ L - LinearMap.id).toContinuousLinearMap‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun A => ?_
  change ‖opExp θ L A - A‖ ≤ 2 * ‖A‖
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (gkForm_contract hL hθ A) le_rfl)

theorem outerSiteClock_opNorm_le_two {Ω α : Type} [DecidableEq Ω] [Fintype α]
    {D Y : Finset Ω} {x : Ω} (h : D ⊆ Y) (hx : x ∈ D) (q : ℕ) (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset Ω) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : α → LocalObs {x} q) (θ : ℝ) (hθ : 0 ≤ θ) :
    ‖(outerSiteClock h hx q β κ hκ Φ hΦ F θ).toContinuousLinearMap‖ ≤ 2 :=
  gk_clock_opNorm_le_two (outerSiteGen_gk h hx q β κ hκ Φ hΦ F) hθ

variable {d : ℕ} {α : Type} [Fintype α] (q : ℕ) (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)

theorem clockSystem_bound_two (θ : ℝ) (hθ : 0 ≤ θ) :
    SystemBound (clockSystem q β κ hκ Φ hΦ F θ) 2 := by
  intro Y D h x hx
  rw [clockSystem_valid _ _ _ _ _ _ _ θ h hx]
  exact outerSiteClock_opNorm_le_two h hx q β κ hκ Φ hΦ (F x) θ hθ

theorem clockSystem_bound (θ : ℝ) (hθ : 0 ≤ θ) (s₀ : ℝ) :
    SystemBound (clockSystem q β κ hκ Φ hΦ F θ) (samplerBound β κ s₀) := by
  intro Y D h x hx
  exact (clockSystem_bound_two q β κ hκ Φ hΦ F θ hθ Y D h x hx).trans
    (samplerBound_ge_two β κ s₀)

end StationaryStates.Common
