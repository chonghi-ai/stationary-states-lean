import StationaryStates.Common.IsingSite

/-! Classical version of Lemma 9.3 evaluated on every full configuration. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable (β κ J : ℝ) (hκ : 0 < κ)
    {Y : Finset (Fin 2 → ℤ)} {x : Fin 2 → ℤ} (hx : x ∈ Y)

theorem isingAssign_flip (η : (Fin 2 → ℤ) → Fin 2) :
    isingFlip (⟨x,hx⟩ : ↥Y) (isingAssign Y η) = isingAssign Y (isingFlip x η) := by
  funext y
  simp only [isingFlip, isingAssign, Subtype.ext_iff]

theorem isingDelta_flip (x : Fin 2 → ℤ) (η : (Fin 2 → ℤ) → Fin 2) :
    isingDelta J x (isingFlip x η) = -isingDelta J x η := by
  have h : (∑ y ∈ isingNeighbors x, isingSign (isingFlip x η y)) =
      ∑ y ∈ isingNeighbors x, isingSign (η y) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [isingFlip, if_neg (isingNeighbors_mem.mp hy).ne.symm]
  rw [isingDelta, h, isingDelta, isingFlip, if_pos rfl, isingSign_flip, mul_neg, neg_mul]

theorem isingRate_flip_balance (x : Fin 2 → ℤ) (η : (Fin 2 → ℤ) → Fin 2) :
    isingRate β κ (isingDelta J x η) = Real.exp (-β*isingDelta J x η) *
      isingRate β κ (isingDelta J x (isingFlip x η)) := by
  rw [isingDelta_flip, ← isingRate_balance]

theorem isingSite_cylinder_mem (x : Fin 2 → ℤ) (Y : Finset (Fin 2 → ℤ))
    (f : Config Y 2 → ℂ) :
    ∃ Z g, siteLimit (quasiInclusion 2 2) (isingSystem β κ J hκ) x (isingCylinder Y f) =
      isingCylinder Z g := by
  have h := Finset.subset_union_right (s₁ := Y) (s₂ := latticeBall 1 x)
  rw [isingSite_cylinder, ← isingCylinder_embed (Finset.subset_union_left (s₁ := Y)
    (s₂ := latticeBall 1 x)), isingLocal_formula β κ J (h (center_in_ball _ _)) h]
  exact ⟨_,_,rfl⟩

theorem isingSite_preserves (x : Fin 2 → ℤ) :
    Set.MapsTo (siteLimit (quasiInclusion 2 2) (isingSystem β κ J hκ) x)
      isingDiagonal isingDiagonal :=
  Set.MapsTo.closure (fun _ ⟨Y,f,hf⟩ => hf.symm ▸ isingSite_cylinder_mem β κ J hκ x Y f)
    (ContinuousLinearMap.continuous _)

theorem isingSite_eval (x : Fin 2 → ℤ) (η : (Fin 2 → ℤ) → Fin 2)
    {A : QuasiLocal 2 2} (hA : A ∈ isingDiagonal) :
    isingEval η (siteLimit (quasiInclusion 2 2) (isingSystem β κ J hκ) x A) =
      (isingRate β κ (isingDelta J x η) : ℂ) * (isingEval (isingFlip x η) A - isingEval η A) := by
  let P := siteLimit (quasiInclusion 2 2) (isingSystem β κ J hκ) x
  let F := fun B => (isingRate β κ (isingDelta J x η) : ℂ) *
    (isingEval (isingFlip x η) B - isingEval η B)
  refine closure_minimal (t := {B | isingEval η (P B) = F B}) ?_
    (isClosed_eq ((isingEval η).continuous.comp P.continuous) (by unfold F; fun_prop)) hA
  rintro _ ⟨Z,g,rfl⟩
  change isingEval η (P (isingCylinder Z g)) = F _
  unfold F P
  have h := Finset.subset_union_right (s₁ := Z) (s₂ := latticeBall 1 x)
  rw [isingSite_cylinder, ← isingCylinder_embed (Finset.subset_union_left (s₁ := Z)
    (s₂ := latticeBall 1 x)), isingLocal_formula β κ J (h (center_in_ball _ _)) h,
    isingEval_cylinder, isingDelta_read _ _ _ h, isingAssign_flip,
    isingEval_cylinder, isingEval_cylinder]

end StationaryStates.Common
