import StationaryStates.Common.ShiftCoefficients

/-! Translation of a single labelled site and covariance of both finite local maps. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {d q : ℕ} {D W Z : Finset (Fin d → ℤ)} {v w x : Fin d → ℤ}

variable {α : Type} [Fintype α] (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)
    (htr : InteractionTranslates Φ) (hf : SiteTranslates F)

theorem regionEmbed_of_entries (h : D = Z) (hd : D ⊆ W) (hz : Z ⊆ W)
    (A : LocalObs D q) (B : LocalObs Z q)
    (he : ∀ σ τ : Config D q, A σ τ =
      B (fun y => σ ⟨y.val,h.symm.subset y.property⟩)
        (fun y => τ ⟨y.val,h.symm.subset y.property⟩)) :
    regionEmbed hd q A = regionEmbed hz q B := by
  subst Z
  exact congrArg (regionEmbed hd q) (Matrix.ext fun σ τ => he σ τ)

omit [Fintype α] in
include hf in
theorem shiftOuterSpin (v : Fin d → ℤ) (hx : x ∈ W) (a : α) :
    interactionTransport W (-v) q (outerSpin F hx a) =
      outerSpin F (shiftRegion_add_mem v hx) a := by
  rw [outerSpin, shiftRegion_embed, outerSpin]
  have h : shiftRegion v {x} = {x+v} := by
    rw [shiftRegion, Finset.image_singleton, sub_neg_eq_add]
  apply regionEmbed_of_entries h
  intro σ τ
  rw [interactionTransport_apply, hf x a, hf (x+v) a]
  change F 0 a _ _ = F 0 a _ _
  apply congrArg₂ (F 0 a)
  · funext i
    exact congrArg σ (Subtype.ext (by simp))
  · funext i
    exact congrArg τ (Subtype.ext (by simp))

include htr in
theorem shiftOuterHam (v : Fin d → ℤ) (h : D ⊆ W) :
    interactionTransport W (-v) q (outerHam Φ h) = outerHam Φ (shiftRegion_mono v h) := by
  rw [outerHam, outerHam, shiftRegion_embed, shiftHamiltonian Φ htr]

def SystemShift (T : FiniteSystem d q) : Prop :=
  ∀ (v : Fin d → ℤ) (W D : Finset (Fin d → ℤ)), D ⊆ W → ∀ x ∈ D, ∀ A,
    interactionTransport W (-v) q (T W D x A) =
      T (shiftRegion v W) (shiftRegion v D) (x+v) (interactionTransport W (-v) q A)

include htr hf

theorem lindbladSystem_shift : SystemShift (lindbladSystem q β κ hκ Φ hΦ F) := by
  intro v Y X h y hy A
  rw [system_expanded β κ hκ Φ hΦ F h hy,
    system_expanded β κ hκ Φ hΦ F (shiftRegion_mono v h) (shiftRegion_add_mem v hy)]
  exact shiftTimeGen v β κ hκ _ _ _ _ _ _ (shiftOuterHam Φ htr v h)
    (shiftOuterSpin F hf v (h hy)) A

theorem clockSystem_shift (θ : ℝ) : SystemShift (clockSystem q β κ hκ Φ hΦ F θ) := by
  intro v Y X h y hy A
  have hc := lindbladSystem_shift β κ hκ Φ hΦ F htr hf v Y X h y hy
  have ht := shiftRegion_mono v h
  have hs := shiftRegion_add_mem v hy
  simp only [lindbladSystem_valid _ _ _ _ _ _ _ h hy, lindbladSystem_valid _ _ _ _ _ _ _ ht hs] at hc
  rw [clockSystem_valid _ _ _ _ _ _ _ _ h hy, clockSystem_valid _ _ _ _ _ _ _ _ ht hs,
    outerSiteClock, outerSiteClock, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.id_apply, map_sub]
  exact congrArg (· - interactionTransport Y (-v) q A)
    (opExp_intertwine θ _ _ (interactionTransport Y (-v) q).toAlgEquiv.toLinearEquiv.toLinearMap
      (fun B => (hc B).symm) A).symm

end StationaryStates.Common
