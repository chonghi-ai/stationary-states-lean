import StationaryStates.Common.Regions

/-!
A strict three-level inclusion on the chain. The intermediate configuration
omits site 1. Both an allowed and a forbidden matrix entry are tested.
-/
noncomputable section

namespace StationaryStates.Common

open scoped Classical

/-- Extending a Pauli flip at site zero through {0,2} to {0,1,2}. The direct
and iterated maps agree. Flipping the spectator site changes the entry to zero. -/
theorem threeLevel_flip :
    let X : Finset ℤ := {0}
    let Y : Finset ℤ := {0, 2}
    let Z : Finset ℤ := {0, 1, 2}
    let h : X ⊆ Y := by decide
    let g : Y ⊆ Z := by decide
    let A := singleAlgebra (0 : ℤ) 2 spinFlip
    let B := regionEmbed g 2 (regionEmbed h 2 A)
    let σ : Config Z 2 := fun _ => 0
    let τ : Config Z 2 := fun i => if i.val = 0 then 1 else 0
    let υ : Config Z 2 := fun i => if i.val = 2 then 0 else 1
    X ⊂ Y ∧ Y ⊂ Z ∧ B = regionEmbed (h.trans g) 2 A ∧ B σ τ = 1 ∧ B σ υ = 0 := by
  intro X Y Z h g A B σ τ υ
  have hh : X ⊂ Y := by decide
  have hg : Y ⊂ Z := by decide
  have he : B = regionEmbed (h.trans g) 2 A := regionEmbed_trans h g A
  refine ⟨hh, hg, he, ?_, ?_⟩
  · have ho : AgreeOff X σ τ := by
      intro i hi
      have hn : i.val ≠ 0 := fun e => hi (Finset.mem_singleton.mpr e)
      exact (if_neg hn).symm
    rw [he, regionEmbed_apply, if_pos ho]
    change spinFlip 0 (if (0 : ℤ) = 0 then 1 else 0) = 1
    simp [spinFlip]
  · have ho : ¬ AgreeOff X σ υ := by
      intro heq
      have ht := heq ⟨1, by decide⟩ (by decide)
      change (0 : Fin 2) = (if (1 : ℤ) = 2 then 0 else 1) at ht
      revert ht
      decide
    rw [he, regionEmbed_apply, if_neg ho]

end StationaryStates.Common
