import StationaryStates.Common.IsingAdjoin

/-! Evaluation on the diagonal algebra as an isometric star homomorphism. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

theorem isingSymbol_one : isingSymbol 1 = 1 := by
  ext η
  rw [isingSymbol_apply, ← map_one (regionToAmbient (quasiInclusion 2 2) ∅), isingEval_region,
    Matrix.one_apply_eq]
  rfl

theorem isingSymbol_mul_cylinder (U V : Finset (Fin 2 → ℤ)) (f : Config U 2 → ℂ)
    (g : Config V 2 → ℂ) :
    isingSymbol (isingCylinder U f * isingCylinder V g) =
      isingSymbol (isingCylinder U f) * isingSymbol (isingCylinder V g) := by
  rw [← isingCylinder_embed (show U ⊆ U ∪ V from Finset.subset_union_left) f,
    ← isingCylinder_embed (show V ⊆ U ∪ V from Finset.subset_union_right) g]
  ext η
  simp only [ContinuousMap.mul_apply, isingSymbol_apply, isingCylinder, ← map_mul,
    diagonal_mul_diagonal, isingEval_region, Matrix.diagonal_apply_eq]

theorem isingSymbol_mul {A B : QuasiLocal 2 2} (hA : A ∈ isingDiagonal)
    (hB : B ∈ isingDiagonal) :
    isingSymbol (A*B) = isingSymbol A * isingSymbol B := by
  refine closure_minimal (t := {X | isingSymbol (X*B) = isingSymbol X * isingSymbol B}) ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) hA
  rintro _ ⟨U,f,rfl⟩
  refine closure_minimal (t := {X | isingSymbol (isingCylinder U f * X) =
    isingSymbol (isingCylinder U f) * isingSymbol X}) ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) hB
  rintro _ ⟨V,g,rfl⟩
  exact isingSymbol_mul_cylinder U V f g

theorem isingSymbol_star {A : QuasiLocal 2 2} (hA : A ∈ isingDiagonal) :
    isingSymbol (star A) = star (isingSymbol A) := by
  refine closure_minimal (t := {X | isingSymbol (star X) = star (isingSymbol X)}) ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) hA
  rintro _ ⟨U,f,rfl⟩
  change isingSymbol (star (isingCylinder U f)) = star (isingSymbol (isingCylinder U f))
  ext η
  rw [isingCylinder_star, ContinuousMap.star_apply, isingSymbol_apply, isingSymbol_apply,
    isingEval_cylinder, isingEval_cylinder]
  rfl

theorem isingDiagonal_mem (A : isingDiagonalAlgebra) : A.val ∈ isingDiagonal :=
  isingDiagonalAlgebra_eq ▸ A.property

def isingDiagonalHom : isingDiagonalAlgebra →⋆ₐ[ℂ] C((Fin 2 → ℤ) → Fin 2, ℂ) where
  toFun A := isingSymbol A.val
  map_zero' := isingSymbol.map_zero
  map_one' := isingSymbol_one
  map_add' A B := isingSymbol.map_add A.val B.val
  map_mul' A B := isingSymbol_mul (isingDiagonal_mem A) (isingDiagonal_mem B)
  commutes' c := by
    change isingSymbol (algebraMap ℂ (QuasiLocal 2 2) c) = _
    rw [Algebra.algebraMap_eq_smul_one, map_smul, isingSymbol_one, Algebra.algebraMap_eq_smul_one]
  map_star' A := isingSymbol_star (isingDiagonal_mem A)

theorem isingDiagonalHom_isometry : Isometry isingDiagonalHom := by
  apply Isometry.of_dist_eq
  intro A B
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact isingSymbol_norm (isingDiagonal_mem (A-B))

end StationaryStates.Common
