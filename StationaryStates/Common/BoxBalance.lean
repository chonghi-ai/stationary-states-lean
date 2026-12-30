import StationaryStates.Common.BoxGenerator

/-! Transport detailed balance from the energy basis of a Hermitian matrix.
The generator uses the fixed eigenbasis of boxGen throughout. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι α : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (H : Obs ι) (hH : H.IsHermitian) (F : α → Obs ι)

/-- Invariance of the KMS pairing with the actual normalized exponential. -/
theorem boxKMS_basis (A B : Obs ι) :
    let C := basisChange hH.eigenvectorUnitary
    kmsForm (boxGibbs β H hH) A B =
      kmsForm (energyGibbs β hH.eigenvalues) (C A) (C B) := by
  intro C
  unfold kmsForm
  rw [← basisChange_trace hH.eigenvectorUnitary]
  simp only [map_mul, basisChange_adjoint, boxGibbs_sqrt_basis, C]

variable (hF : ∀ a, (F a).IsHermitian)
include hF

theorem boxPreGen_sandwich (A : Obs ι) :
    let S := CFC.sqrt (boxGibbs β H hH).mat
    boxPreGen β κ H hH F (S * A * S) = S * boxGen β κ H hH F A * S := by
  intro S
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  simp only [S, boxPreGen_basis, map_mul, boxGibbs_sqrt_basis, boxGen_basis]
  exact energyPreGen_sandwich β κ hH.eigenvalues
    (fun a => basisChange hH.eigenvectorUnitary (F a))
    (fun a => basisChange_hermitian _ (hF a)) _

theorem boxPreGen_stationary :
    boxPreGen β κ H hH F (boxGibbs β H hH).mat = 0 := by
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  rw [boxPreGen_basis, boxGibbs_basis, map_zero]
  exact energyPreGen_stationary β κ hH.eigenvalues
    (fun a => basisChange hH.eigenvectorUnitary (F a))
    (fun a => basisChange_hermitian _ (hF a))

theorem boxGen_kms :
    IsKMSAdjoint (boxGibbs β H hH) (boxGen β κ H hH F) (boxGen β κ H hH F) := by
  intro X Y
  rw [boxKMS_basis, boxKMS_basis, boxGen_basis, boxGen_basis]
  exact energyGen_kms β κ hH.eigenvalues
    (fun a => basisChange hH.eigenvectorUnitary (F a))
    (fun a => basisChange_hermitian _ (hF a)) _ _

theorem boxGen_kms_nonpos (A : Obs ι) :
    kmsForm (boxGibbs β H hH) A (boxGen β κ H hH F A) ≤ 0 := by
  rw [boxKMS_basis, boxGen_basis]
  exact energyGen_kms_nonpos β κ hH.eigenvalues
    (fun a => basisChange hH.eigenvectorUnitary (F a))
    (fun a => basisChange_hermitian _ (hF a)) _

end StationaryStates.Common
