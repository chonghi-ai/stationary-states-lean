import StationaryStates.Common.LRStrength

/-! Translation acts by moving sites and preserving each spin value.
Both matrix indices use the same pullback. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ}

def configPullback (Z : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (q : ℕ) :
    Config (Z.image (fun y => y - x)) q ≃ Config Z q where
  toFun σ y := σ ⟨y.val - x, Finset.mem_image.mpr ⟨y.val, y.property, rfl⟩⟩
  invFun τ z := τ ⟨z.val + x, by
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp z.property
    rw [← he, sub_add_cancel]
    exact hy⟩
  left_inv σ := by
    funext z
    apply congrArg σ
    exact Subtype.ext (add_sub_cancel_right z.val x)
  right_inv τ := by
    funext y
    apply congrArg τ
    exact Subtype.ext (sub_add_cancel y.val x)

def interactionTransport (Z : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (q : ℕ) :
    LocalObs Z q ≃⋆ₐ[ℂ] LocalObs (Z.image (fun y => y - x)) q :=
  fromCoords (configPullback Z x q)

theorem interactionTransport_apply (Z : Finset (Fin d → ℤ)) (x : Fin d → ℤ)
    (A : LocalObs Z q) (σ τ : Config (Z.image (fun y => y - x)) q) :
    interactionTransport Z x q A σ τ =
      A (fun y => σ ⟨y.val - x, Finset.mem_image.mpr ⟨y.val, y.property, rfl⟩⟩)
        (fun y => τ ⟨y.val - x, Finset.mem_image.mpr ⟨y.val, y.property, rfl⟩⟩) := rfl

def InteractionTranslates (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) : Prop :=
  ∀ (Z : Finset (Fin d → ℤ)) (x : Fin d → ℤ),
    Φ (Z.image (fun y => y - x)) = interactionTransport Z x q (Φ Z)

theorem InteractionTranslates.norm_eq
    {Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q} (hc : InteractionTranslates Φ)
    (Z : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    ‖Φ Z‖ = ‖Φ (Z.image (fun y => y - x))‖ := by
  letI : CStarAlgebra (LocalObs Z q) := {}
  letI : CStarAlgebra (LocalObs (Z.image (fun y => y - x)) q) := {}
  rw [hc Z x]
  exact (StarAlgEquiv.norm_map (interactionTransport Z x q) (Φ Z)).symm

end StationaryStates.Common
