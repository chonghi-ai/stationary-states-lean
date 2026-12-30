import StationaryStates.Batch15

/-! Faithfulness and the KMS inner product in the original finite box. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- Pull the strictly positive Gibbs matrix back by the spectral unitary. -/
theorem boxGibbs_faithful (β : ℝ) (H : Obs ι) (hH : H.IsHermitian) :
    (boxGibbs β H hH).mat.PosDef := by
  rw [← (basisChange hH.eigenvectorUnitary).symm_apply_apply (boxGibbs β H hH).mat,
    boxGibbs_basis, basisChange_symm_apply]
  exact (energyGibbs_faithful β hH.eigenvalues).mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_of_isUnit (Unitary.toUnits hH.eigenvectorUnitary).isUnit)

/-- The square-root weighted trace pairing is a genuine inner product. -/
theorem boxKMS_inner (β : ℝ) (H : Obs ι) (hH : H.IsHermitian) :
    ∃ p : InnerProductSpace.Core ℂ (Obs ι), ∀ A B, p.inner A B = kmsForm (boxGibbs β H hH) A B := by
  obtain ⟨p, hp⟩ := kmsForm_isInnerProduct (boxGibbs β H hH) (boxGibbs_faithful β H hH)
  exact ⟨p, fun A B => congrFun (congrFun hp A) B⟩

end StationaryStates.Common
