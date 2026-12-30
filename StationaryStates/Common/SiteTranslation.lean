import StationaryStates.Common.SamplerBudget

/-! Translation of the one-site data in A L355–377 and B L369–391.
The spin value stays fixed when the site moves. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ}

/-- Reindex both matrix coordinates by the unique identification of the two
singletons that preserves the spin value. -/
def siteTransport (x y : Fin d → ℤ) (q : ℕ) :
    LocalObs {x} q ≃⋆ₐ[ℂ] LocalObs {y} q :=
  fromCoords ((singleCoords y q).trans (singleCoords x q).symm)

/-- The pullback of a configuration at the translated site uses its value at x + v. -/
theorem siteTransport_translate_apply (x v : Fin d → ℤ) (A : LocalObs {x} q)
    (σ τ : Config {x + v} q) :
    siteTransport x (x + v) q A σ τ =
      A (fun _ => σ ⟨x + v, Finset.mem_singleton_self _⟩)
        (fun _ => τ ⟨x + v, Finset.mem_singleton_self _⟩) := rfl

theorem siteTransport_norm (x y : Fin d → ℤ) (A : LocalObs {x} q) :
    ‖siteTransport x y q A‖ = ‖A‖ := by
  letI : CStarAlgebra (LocalObs {x} q) := {}
  letI : CStarAlgebra (LocalObs {y} q) := {}
  exact StarAlgEquiv.norm_map (siteTransport x y q) A

variable {α : Type}

/-- Only translation of each labelled matrix from the origin is needed here. -/
def SiteTranslates (F : (x : Fin d → ℤ) → α → LocalObs {x} q) : Prop :=
  ∀ x a, F x a = siteTransport 0 x q (F 0 a)

variable [Fintype α] {F : (x : Fin d → ℤ) → α → LocalObs {x} q}

theorem SiteTranslates.square_eq (h : SiteTranslates F) (x : Fin d → ℤ) :
    ∑ a, ‖F x a‖ ^ 2 = ∑ a, ‖F 0 a‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro a _
  rw [h x a, siteTransport_norm]

theorem SiteTranslates.squareBound (h : SiteTranslates F) :
    SiteSquareBound F (∑ a, ‖F 0 a‖ ^ 2) :=
  fun x => (h.square_eq x).le

end StationaryStates.Common
