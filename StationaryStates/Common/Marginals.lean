import StationaryStates.Common.Restriction
import StationaryStates.Common.Bell

/-!
Check the actual regional restriction against the two product formulas of
Batch 01 and against an entangled two-site state in the same site basis.
-/

noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Classical ComplexOrder

section Coordinates
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Transport a density matrix and its two proofs to the original basis. -/
def Density.ofCoords (e : ι ≃ κ) (ρ : Density κ) : Density ι where
  mat := fromCoords e ρ.mat
  positive := ρ.positive.submatrix e
  normalized := (trace_fromCoords e ρ.mat).trans ρ.normalized

theorem ofCoords_pairing (e : ι ≃ κ) (ρ : Density κ) (A : Obs κ) :
    ((Density.ofCoords e ρ).mat * fromCoords e A).trace = (ρ.mat * A).trace := by
  change (fromCoords e ρ.mat * fromCoords e A).trace = _
  rw [← map_mul, trace_fromCoords]

end Coordinates

variable {S : Type} [DecidableEq S] {X Y : Finset S} {q : ℕ}

/-- Both marginals of a product on X and its relative complement.
The two factors have no assumption of strict positivity. -/
theorem restrictState_tensor (h : X ⊆ Y)
    (ρ : Density (Config X q)) (σ : Density (Config (Y \ X) q)) :
    let τ := Density.ofCoords (splitCfg h q) (ρ.tensor σ)
    restrictState h τ = ρ ∧
    restrictState (show Y \ X ⊆ Y from Finset.sdiff_subset) τ = σ := by
  intro τ
  constructor
  · apply Density.eq_of_mat
    apply eq_of_trace_tests
    intro A
    rw [restrictState_pairing]
    change ((Density.ofCoords (splitCfg h q) (ρ.tensor σ)).mat *
      fromCoords (splitCfg h q) (leftEmbed _ _ A)).trace = _
    rw [ofCoords_pairing]
    exact (ρ.tensor_restrict σ A 1).1
  · apply Density.eq_of_mat
    apply eq_of_trace_tests
    intro B
    rw [restrictState_pairing, regionEmbed_sdiff h]
    unfold τ
    rw [ofCoords_pairing]
    exact (ρ.tensor_restrict σ 1 B).2

/-- For any two distinct sites the Bell state restricts to the normalized
identity on each singleton, as equality of density matrices. -/
theorem restrictState_bell {x y : S} (h : x ≠ y) :
    let τ := Density.ofCoords (pairCoords h 2) bell
    restrictState (X := {x}) (Y := {x,y}) (by simp) τ =
      Density.ofCoords (singleCoords x 2) (mixed (Fin 2)) ∧
    restrictState (X := {y}) (Y := {x,y}) (by simp) τ =
      Density.ofCoords (singleCoords y 2) (mixed (Fin 2)) := by
  intro τ
  constructor
  · apply Density.eq_of_mat
    apply eq_of_trace_tests
    intro M
    obtain ⟨A, rfl⟩ := (singleAlgebra x 2).surjective M
    rw [restrictState_pairing]
    change (τ.mat * regionEmbed (X := {x}) (Y := {x,y}) (by simp) 2
      (singleAlgebra x 2 A)).trace = _
    rw [regionEmbed_atFirst h]
    change ((Density.ofCoords (pairCoords h 2) bell).mat *
      fromCoords (pairCoords h 2) (leftEmbed _ _ A)).trace =
      ((Density.ofCoords (singleCoords x 2) (mixed (Fin 2))).mat *
        fromCoords (singleCoords x 2) A).trace
    rw [ofCoords_pairing, ofCoords_pairing]
    exact (bell_pairing A 1).1
  · apply Density.eq_of_mat
    apply eq_of_trace_tests
    intro M
    obtain ⟨B, rfl⟩ := (singleAlgebra y 2).surjective M
    rw [restrictState_pairing]
    change (τ.mat * regionEmbed (X := {y}) (Y := {x,y}) (by simp) 2
      (singleAlgebra y 2 B)).trace = _
    rw [regionEmbed_atSecond h]
    change ((Density.ofCoords (pairCoords h 2) bell).mat *
      fromCoords (pairCoords h 2) (rightEmbed _ _ B)).trace =
      ((Density.ofCoords (singleCoords y 2) (mixed (Fin 2))).mat *
        fromCoords (singleCoords y 2) B).trace
    rw [ofCoords_pairing, ofCoords_pairing]
    exact (bell_pairing 1 B).2

end StationaryStates.Common
