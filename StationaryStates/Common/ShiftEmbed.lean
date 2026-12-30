import StationaryStates.Common.ShiftRegion

/-! Natural action on support inclusions and every term of a finite Hamiltonian. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {d q : ℕ} {D W Z : Finset (Fin d → ℤ)} {v w x : Fin d → ℤ}

theorem shiftRegion_agree (v : Fin d → ℤ) (D : Finset (Fin d → ℤ))
    (σ τ : Config (shiftRegion v W) q) :
    AgreeOff D (configPullback W (-v) q σ) (configPullback W (-v) q τ) ↔
      AgreeOff (shiftRegion v D) σ τ := by
  constructor
  · intro h i hi
    obtain ⟨i,hi'⟩ := i
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi'
    exact h ⟨y,hy⟩ fun he => hi (Finset.mem_image.mpr ⟨y,he,rfl⟩)
  · intro h i hi
    exact h ⟨i.val - (-v), Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩
      (by simpa only [shiftRegion_mem, sub_neg_eq_add, add_sub_cancel_right] using hi)

theorem shiftRegion_embed (v : Fin d → ℤ) (h : D ⊆ W) (A : LocalObs D q) :
    interactionTransport W (-v) q (regionEmbed h q A) =
      regionEmbed (shiftRegion_mono v h) q (interactionTransport D (-v) q A) := by
  ext σ τ
  change regionEmbed h q A (configPullback W (-v) q σ) (configPullback W (-v) q τ) = _
  rw [regionEmbed_apply, regionEmbed_apply, shiftRegion_agree v D]
  rfl

theorem shiftTransport_norm (v : Fin d → ℤ) (D : Finset (Fin d → ℤ)) (A : LocalObs D q) :
    ‖interactionTransport D (-v) q A‖ = ‖A‖ := by
  letI : CStarAlgebra (LocalObs D q) := {}
  letI : CStarAlgebra (LocalObs (D.image (fun y => y - (-v))) q) := {}
  exact StarAlgEquiv.norm_map (interactionTransport D (-v) q) A

theorem shiftHamiltonian (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q)
    (htr : InteractionTranslates Φ) (v : Fin d → ℤ) (D : Finset (Fin d → ℤ)) :
    interactionTransport D (-v) q (boxHamiltonian D q Φ) =
      boxHamiltonian (shiftRegion v D) q Φ := by
  rw [boxHamiltonian, boxHamiltonian, map_sum]
  refine Fintype.sum_equiv (shiftSubsets v D) _ _ fun Y => ?_
  rw [shiftRegion_embed]
  exact congrArg (regionEmbed (shiftRegion_mono v (Finset.mem_powerset.mp Y.property)) q)
    (htr Y.val (-v)).symm

open scoped Matrix.Norms.Operator in
theorem shiftPhase (v : Fin d → ℤ) (H : LocalObs D q) (t : ℝ) :
    interactionTransport D (-v) q (relativePhase H t) =
      relativePhase (interactionTransport D (-v) q H) t := by
  have hc : Continuous (interactionTransport D (-v) q) :=
    (interactionTransport D (-v) q).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  rw [relativePhase_eq, relativePhase_eq, NormedSpace.map_exp _ hc, map_smul]

end StationaryStates.Common
