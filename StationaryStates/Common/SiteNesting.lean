import StationaryStates.Batch40

/-! Transport the same support Hamiltonian and the same single-site inputs
first into W, then into Y. The observable may occupy all of W. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {Ω α : Type} [DecidableEq Ω] [Fintype α] {D W Y : Finset Ω} {x : Ω}
variable (h : W ⊆ Y) (g : D ⊆ W) (hx : x ∈ D) (q : ℕ) (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset Ω) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : α → LocalObs {x} q)

set_option maxHeartbeats 1000000 in
theorem outerSiteGen_nested (A : LocalObs W q) :
    outerSiteGen (g.trans h) hx q β κ hκ Φ hΦ F (regionEmbed h q A) =
      regionEmbed h q (outerSiteGen g hx q β κ hκ Φ hΦ F A) := by
  let H := boxHamiltonian D q Φ
  have hH := boxHamiltonian_hermitian D q Φ hΦ
  let S := fun a => regionEmbed (Finset.singleton_subset_iff.mpr hx) q (F a)
  have hnest := timeGen_inside h q β κ hκ (regionEmbed g q H)
    (regionEmbed_hermitian g q H hH) (fun a => regionEmbed g q (S a)) A
  unfold outerSiteGen
  simp only [timeGen_apply, S, H, regionEmbed_trans] at hnest ⊢
  exact hnest

theorem outerSiteClock_nested (θ : ℝ) (A : LocalObs W q) :
    outerSiteClock (g.trans h) hx q β κ hκ Φ hΦ F θ (regionEmbed h q A) =
      regionEmbed h q (outerSiteClock g hx q β κ hκ Φ hΦ F θ A) := by
  simp only [outerSiteClock, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  exact congrArg (· - regionEmbed h q A)
    (opExp_intertwine θ _ _ (regionEmbed h q).toAlgHom.toLinearMap
      (outerSiteGen_nested h g hx q β κ hκ Φ hΦ F) A)

end StationaryStates.Common
