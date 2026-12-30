import StationaryStates.Common.IsingSymbolStar

/-! The diagonal algebra is exactly C(Ω,ℂ). Its image is closed by
isometry, and the singleton cylinders separate points. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

theorem isingDiagonalHom_separates : isingDiagonalHom.range.SeparatesPoints := by
  intro η ξ hne
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  let Y : Finset (Fin 2 → ℤ) := {x}
  let i : ↥Y := ⟨x,Finset.mem_singleton_self _⟩
  let f := fun σ : Config Y 2 => if σ i = η x then (1:ℂ) else 0
  have hA : isingCylinder Y f ∈ isingDiagonalAlgebra := by
    change isingCylinder Y f ∈ (isingDiagonalAlgebra : Set (QuasiLocal 2 2))
    rw [isingDiagonalAlgebra_eq]
    exact isingCylinder_mem _ _
  let A : isingDiagonalAlgebra := ⟨_,hA⟩
  refine ⟨_,⟨isingDiagonalHom A,⟨A,rfl⟩,rfl⟩,?_⟩
  change isingEval η (isingCylinder Y f) ≠ isingEval ξ (isingCylinder Y f)
  rw [isingEval_cylinder, isingEval_cylinder]
  change (if η x = η x then (1:ℂ) else 0) ≠ (if ξ x = η x then (1:ℂ) else 0)
  rw [if_pos rfl, if_neg (Ne.symm hx)]
  exact one_ne_zero

theorem isingDiagonalHom_surjective : Function.Surjective isingDiagonalHom := by
  haveI : IsClosed (isingDiagonalAlgebra : Set (QuasiLocal 2 2)) :=
    isingZAlgebra.isClosed_topologicalClosure
  haveI : CompleteSpace isingDiagonalAlgebra := IsClosed.completeSpace_coe
  have hc : IsClosed (isingDiagonalHom.range : Set C((Fin 2 → ℤ) → Fin 2, ℂ)) :=
    isingDiagonalHom_isometry.isClosedEmbedding.isClosed_range
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    isingDiagonalHom.range isingDiagonalHom_separates
  apply Set.range_eq_univ.mp
  change (isingDiagonalHom.range : Set C((Fin 2 → ℤ) → Fin 2, ℂ)) = Set.univ
  rw [← hc.closure_eq, ← StarSubalgebra.topologicalClosure_coe, h, StarSubalgebra.coe_top]

def isingDiagonalEquiv : isingDiagonalAlgebra ≃⋆ₐ[ℂ] C((Fin 2 → ℤ) → Fin 2, ℂ) :=
  StarAlgEquiv.ofBijective isingDiagonalHom
    ⟨isingDiagonalHom_isometry.injective,isingDiagonalHom_surjective⟩

theorem isingDiagonalEquiv_isometry : Isometry isingDiagonalEquiv := isingDiagonalHom_isometry

theorem isingDiagonalEquiv_apply (A : isingDiagonalAlgebra) (η : (Fin 2 → ℤ) → Fin 2) :
    isingDiagonalEquiv A η = isingEval η A.val := rfl

theorem isingSymbol_image :
    isingSymbol '' isingDiagonal = Set.univ := by
  apply Set.eq_univ_of_forall
  intro f
  obtain ⟨A,hA⟩ := isingDiagonalEquiv.surjective f
  exact ⟨A.val, isingDiagonal_mem A, hA⟩

end StationaryStates.Common
