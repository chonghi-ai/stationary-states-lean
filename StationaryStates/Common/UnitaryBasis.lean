import StationaryStates.Batch11

/-! Unitary change of coordinates. The columns of U are the new basis
vectors in old coordinates. Both directions are complex star-algebra maps. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : unitary (Obs ι))

def basisChange : Obs ι ≃⋆ₐ[ℂ] Obs ι :=
  (Unitary.conjStarAlgAut ℂ (Obs ι) U).symm

theorem basisChange_apply (A : Obs ι) :
    basisChange U A = (U : Obs ι)ᴴ * A * (U : Obs ι) := rfl

theorem basisChange_symm_apply (A : Obs ι) :
    (basisChange U).symm A = (U : Obs ι) * A * (U : Obs ι)ᴴ := rfl

theorem basisChange_trace (A : Obs ι) : (basisChange U A).trace = A.trace := by
  have h : (U : Obs ι) * (U : Obs ι)ᴴ = 1 := U.property.2
  rw [basisChange_apply, Matrix.trace_mul_cycle, h, Matrix.one_mul]

theorem basisChange_symm_trace (A : Obs ι) : ((basisChange U).symm A).trace = A.trace := by
  have h : (U : Obs ι)ᴴ * (U : Obs ι) = 1 := U.property.1
  rw [basisChange_symm_apply, Matrix.trace_mul_cycle, h, Matrix.one_mul]

theorem basisChange_adjoint (A : Obs ι) : basisChange U Aᴴ = (basisChange U A)ᴴ :=
  map_star (basisChange U) A

theorem basisChange_symm_adjoint (A : Obs ι) :
    (basisChange U).symm Aᴴ = ((basisChange U).symm A)ᴴ :=
  map_star (basisChange U).symm A

theorem basisChange_hermitian {A : Obs ι} (hA : A.IsHermitian) :
    (basisChange U A).IsHermitian := by
  change (basisChange U A)ᴴ = basisChange U A
  rw [← basisChange_adjoint, hA.eq]

/-- Uniqueness of the positive square root in the new coordinates. -/
theorem basisChange_sqrt {A : Obs ι} (hA : A.PosSemidef) :
    basisChange U (CFC.sqrt A) = CFC.sqrt (basisChange U A) := by
  have ha : 0 ≤ basisChange U A :=
    (hA.conjTranspose_mul_mul_same (U : Obs ι)).nonneg
  have hs : 0 ≤ basisChange U (CFC.sqrt A) :=
    ((CFC.sqrt_nonneg A).posSemidef.conjTranspose_mul_mul_same (U : Obs ι)).nonneg
  symm
  apply (CFC.sqrt_eq_iff _ _ ha hs).mpr
  rw [← map_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]

end StationaryStates.Common
