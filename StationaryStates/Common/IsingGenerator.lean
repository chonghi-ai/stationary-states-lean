import StationaryStates.Common.IsingClassical
import StationaryStates.Common.ClassicalFlip

/-! The lattice generator acts on a cylinder by a finite sum.
Each term vanishes outside its original support. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable (β κ J : ℝ) (hκ : 0 < κ)
    {Y : Finset (Fin 2 → ℤ)} {x : Fin 2 → ℤ} (hx : x ∈ Y)

theorem isingSite_outside (hx' : x ∉ Y) (f : Config Y 2 → ℂ) :
    siteLimit (quasiInclusion 2 2) (isingSystem β κ J hκ) x (isingCylinder Y f) = 0 := by
  have hA := isingCylinder_mem Y f
  apply norm_eq_zero.mp
  rw [← isingSymbol_norm (isingSite_preserves β κ J hκ x hA)]
  apply norm_eq_zero.mpr
  ext η
  have he : isingAssign Y (isingFlip x η) = isingAssign Y η := by
    funext y
    have hy : y.val ≠ x := fun e => hx' (e ▸ y.property)
    simp [isingAssign, isingFlip, hy]
  rw [isingSymbol_apply, isingSite_eval β κ J hκ x η hA,
    isingEval_cylinder, isingEval_cylinder, he, sub_self, mul_zero]
  rfl

theorem isingGenerator_sum (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ) :
    latticeGenerator (quasiInclusion 2 2) (isingSystem β κ J hκ) (isingCylinder Y f) =
      ∑ x ∈ Y, siteLimit (quasiInclusion 2 2) (isingSystem β κ J hκ) x (isingCylinder Y f) :=
  tsum_eq_sum fun _ h => isingSite_outside β κ J hκ h f

theorem isingGenerator_local (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ) :
    ∃ Z g, latticeGenerator (quasiInclusion 2 2) (isingSystem β κ J hκ) (isingCylinder Y f) =
      isingCylinder Z g := by
  rw [isingGenerator_sum]
  refine Finset.sum_induction _ (fun A => ∃ Z g, A = isingCylinder Z g) ?_ ?_
    (fun z _ => isingSite_cylinder_mem β κ J hκ z Y f)
  · rintro _ _ ⟨U,g,rfl⟩ ⟨V,k,rfl⟩
    rw [← isingCylinder_embed (show U ⊆ U ∪ V from Finset.subset_union_left) g,
      ← isingCylinder_embed (show V ⊆ U ∪ V from Finset.subset_union_right) k]
    unfold isingCylinder
    rw [← map_add, diagonal_add]
    exact ⟨_,_,rfl⟩
  · refine ⟨∅, fun _ => 0, ?_⟩
    rw [isingCylinder, diagonal_zero, map_zero]

theorem isingGenerator_eval (Y : Finset (Fin 2 → ℤ)) (f : Config Y 2 → ℂ) :
    let B := latticeGenerator (quasiInclusion 2 2) (isingSystem β κ J hκ) (isingCylinder Y f)
    B ∈ isingDiagonal ∧ CylinderGenerator J (isingRate β κ) Y f B := by
  refine ⟨subset_closure (isingGenerator_local β κ J hκ Y f),fun η => ?_⟩
  rw [isingGenerator_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [isingSite_eval β κ J hκ x η (isingCylinder_mem _ _), isingEval_cylinder, isingEval_cylinder]

end StationaryStates.Common
