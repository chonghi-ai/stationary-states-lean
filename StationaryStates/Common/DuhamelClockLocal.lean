import StationaryStates.Batch42

/-! The local Duhamel estimate for the two true clock increments, including θ=0. -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

theorem clock_increment_lipschitz {ι : Type} [Fintype ι] [DecidableEq ι]
    {L M : Obs ι →ₗ[ℂ] Obs ι} (hL : GKForm L) (hM : GKForm M)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    ‖((opExp θ L - LinearMap.id) - (opExp θ M - LinearMap.id)).toContinuousLinearMap‖ ≤
      θ * ‖(L - M).toContinuousLinearMap‖ := by
  rw [sub_sub_sub_cancel_right]
  exact duhamel_map_bound L M θ hθ (fun _ ht => gkForm_contract hL ht.1)
    (fun _ ht => gkForm_contract hM ht.1)

variable {d q : ℕ} {α : Type} [Fintype α]
    (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)

theorem clock_difference_local (θ : ℝ) (hθ : 0 ≤ θ)
    {Y D D' : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (h : D ⊆ D') (g : D' ⊆ Y) (hx : x ∈ D) :
    let C := clockSystem q β κ hκ Φ hΦ F θ
    let L := lindbladSystem q β κ hκ Φ hΦ F
    ‖(C Y D' x - C Y D x).toContinuousLinearMap‖ ≤
      θ * ‖(L Y D' x - L Y D x).toContinuousLinearMap‖ := by
  dsimp only
  rw [clockSystem_valid _ _ _ _ _ _ _ _ g (h hx),
    clockSystem_valid _ _ _ _ _ _ _ _ (h.trans g) hx,
    lindbladSystem_valid _ _ _ _ _ _ _ g (h hx),
    lindbladSystem_valid _ _ _ _ _ _ _ (h.trans g) hx]
  exact clock_increment_lipschitz (outerSiteGen_gk g (h hx) q β κ hκ Φ hΦ (F x))
    (outerSiteGen_gk (h.trans g) hx q β κ hκ Φ hΦ (F x)) θ hθ

theorem clock_locality_of_lindblad (θ : ℝ) (hθ : 0 ≤ θ) (e : ℕ → ℝ)
    (hl : SystemLocality (lindbladSystem q β κ hκ Φ hΦ F) e) :
    SystemLocality (clockSystem q β κ hκ Φ hΦ F θ) (fun j => θ * e j) := by
  intro Y D D' h g x hx i hi hz
  exact (clock_difference_local β κ hκ Φ hΦ F θ hθ h g hx).trans
    (mul_le_mul_of_nonneg_left (hl Y D D' h g x hx i hi hz) hθ)

end StationaryStates.Common
