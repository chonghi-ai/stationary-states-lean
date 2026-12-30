import StationaryStates.Common.LocalUpdate
import StationaryStates.Common.Reset

/-! A nonunitary update on the first qubit of an actual two-site Bell state. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Classical

variable {S : Type} [DecidableEq S]

/-- Put the reset operators in the singleton configuration basis. -/
def siteReset (x : S) (i : Fin 2) : LocalObs {x} 2 :=
  singleAlgebra x 2 (resetOp i)

theorem siteReset_complete (x : S) : KrausComplete (siteReset x) := by
  unfold KrausComplete
  simpa only [siteReset, map_sum, map_mul, ← Matrix.star_eq_conjTranspose, map_star, map_one]
    using congrArg (singleAlgebra x 2) reset_complete

theorem siteReset_action (x : S) (R : Obs (Fin 2)) :
    preKrausMap (siteReset x) (singleAlgebra x 2 R) =
      singleAlgebra x 2 (R.trace • resetProj) := by
  rw [preKrausMap_apply, ← reset_action]
  simp only [siteReset, map_sum, map_mul, ← Matrix.star_eq_conjTranspose, map_star]

/-- Even after transport to the site, this channel is not unitary conjugation. -/
theorem siteReset_not_unitary (x : S) (U : LocalObs {x} 2) (hU : U * Uᴴ = 1) :
    ¬ (∀ R : LocalObs {x} 2, preKrausMap (siteReset x) R = U * R * Uᴴ) := by
  intro h
  let e := singleAlgebra x 2
  have hu : e.symm U * (e.symm U)ᴴ = 1 := by
    simpa only [map_mul, ← Matrix.star_eq_conjTranspose, map_star, map_one]
      using congrArg e.symm hU
  apply reset_not_unitary (e.symm U) hu
  intro R
  refine (show Function.Injective e from e.injective) ?_
  rw [reset_action, map_mul, map_mul, ← Matrix.star_eq_conjTranspose, map_star,
    StarAlgEquiv.apply_symm_apply]
  exact (siteReset_action x R).symm.trans (h (e R))

/-- Both reduced states and the change of the full state, for any distinct sites.
The second qubit stays maximally mixed while the first is reset to |0⟩. -/
theorem bell_reset {x y : S} (h : x ≠ y) :
    let f : ({x} : Finset S) ⊆ {x,y} := by simp
    let g : ({y} : Finset S) ⊆ {x,y} := by simp
    let ρ := Density.ofCoords (pairCoords h 2) bell
    let σ := updateState (extendKraus_complete f (siteReset_complete x)) ρ
    (restrictState f σ).mat = singleAlgebra x 2 resetProj ∧
    restrictState g σ = Density.ofCoords (singleCoords y 2) (mixed (Fin 2)) ∧
    σ ≠ ρ := by
  intro f g ρ σ
  have hx : (restrictState f σ).mat = singleAlgebra x 2 resetProj := by
    unfold σ
    rw [restrictState_update f (siteReset_complete x), (restrictState_bell h).1]
    change preKrausMap (siteReset x) (singleAlgebra x 2 (mixed (Fin 2)).mat) = _
    rw [siteReset_action, (mixed (Fin 2)).normalized, one_smul]
  have hy : restrictState g σ = restrictState g ρ :=
    restrictState_update_disjoint f g (by simp [h]) (siteReset_complete x) ρ
  refine ⟨hx, hy.trans (restrictState_bell h).2, ?_⟩
  intro he
  rw [he, (restrictState_bell h).1] at hx
  exact reset_ne_mixed ((singleAlgebra x 2).injective hx.symm)

end StationaryStates.Common
