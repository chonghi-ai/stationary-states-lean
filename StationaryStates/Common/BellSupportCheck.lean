import StationaryStates.Common.BellMarginal
import StationaryStates.Common.OuterTrace

/-! An entangled input with stationary marginals but a changing joint matrix. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

/-- A first-site Z jump damps the Bell correlation while preserving both marginals.
The two partial traces of the infinitesimal change are also zero. -/
theorem bell_dephase_marginals {S : Type} [DecidableEq S] {x y : S} (h : x ≠ y)
    (t : ℝ) (ht : 0 < t) :
    let f : ({x} : Finset S) ⊆ {x, y} := by simp
    let g : ({y} : Finset S) ⊆ {x, y} := by simp
    let W := regionEmbed f 2 (singleAlgebra x 2 probeZ)
    let ρ := Density.ofCoords (pairCoords h 2) bell
    let σ := clockPreUpdate 1 1 one_pos 0 Matrix.isHermitian_zero (fun _ : Unit => W) t ρ.mat
    let D := timePreGen 1 1 one_pos 0 Matrix.isHermitian_zero (fun _ : Unit => W) ρ.mat
    partialTrace f 2 σ = partialTrace f 2 ρ.mat ∧
    partialTrace g 2 σ = partialTrace g 2 ρ.mat ∧
    σ ≠ ρ.mat ∧ partialTrace f 2 D = 0 ∧ partialTrace g 2 D = 0 := by
  intro f g W ρ σ D
  have hd : Disjoint ({x} : Finset S) {y} := by simp [h]
  have hx : partialTrace f 2 ρ.mat = (Density.ofCoords (singleCoords x 2) (mixed (Fin 2))).mat :=
    congrArg Density.mat (restrictState_bell h).1
  let H : LocalObs {x} 2 := 0
  let J := fun _ : Unit => singleAlgebra x 2 probeZ
  have hH : H.IsHermitian := Matrix.isHermitian_zero
  refine ⟨?_, ?_, bell_dephase_ne h t ht, ?_, ?_⟩
  · have hi := partialTrace_clockPreUpdate f 2 1 1 one_pos H hH J t ρ.mat
    rw [hx, bell_site_pre_fixed] at hi
    rw [hx]
    simpa only [H, map_zero] using hi
  · simpa only [H, map_zero] using
      partialTrace_clockPreUpdate_disjoint f 2 1 1 one_pos H hH J t g hd ρ.mat
  · have hi := partialTrace_timePreGen f 2 1 1 one_pos H hH J ρ.mat
    rw [hx, bell_site_pre_zero] at hi
    simpa only [H, map_zero] using hi
  · simpa only [H, map_zero] using
      partialTrace_timePreGen_disjoint f 2 1 1 one_pos H hH J g hd ρ.mat

end StationaryStates.Common
