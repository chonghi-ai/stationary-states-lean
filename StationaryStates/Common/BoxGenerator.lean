import StationaryStates.Common.BoxGibbs

/-! Pull the two energy-basis maps back through the eigenvector unitary
chosen by the finite-dimensional spectral theorem. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (H : Obs ι) (hH : H.IsHermitian) (F : α → Obs ι)

/-- Observable generator in the original basis, with transformed inputs. -/
def boxGen : Obs ι →ₗ[ℂ] Obs ι :=
  let C := basisChange hH.eigenvectorUnitary
  let L := energyGen β κ hH.eigenvalues (fun a => C (F a))
  C.symm.toAlgEquiv.toLinearMap.comp (L.comp C.toAlgEquiv.toLinearMap)

/-- Trace predual with the same change of coordinates. -/
def boxPreGen : Obs ι →ₗ[ℂ] Obs ι :=
  let C := basisChange hH.eigenvectorUnitary
  let P := energyPreGen β κ hH.eigenvalues (fun a => C (F a))
  C.symm.toAlgEquiv.toLinearMap.comp (P.comp C.toAlgEquiv.toLinearMap)

theorem boxGen_basis (A : Obs ι) :
    let C := basisChange hH.eigenvectorUnitary
    C (boxGen β κ H hH F A) =
      energyGen β κ hH.eigenvalues (fun a => C (F a)) (C A) := by
  intro C
  exact C.apply_symm_apply _

theorem boxPreGen_basis (ρ : Obs ι) :
    let C := basisChange hH.eigenvectorUnitary
    C (boxPreGen β κ H hH F ρ) =
      energyPreGen β κ hH.eigenvalues (fun a => C (F a)) (C ρ) := by
  intro C
  exact C.apply_symm_apply _

/-- This is the ordinary trace on arbitrary complex matrices. -/
theorem boxGen_dual : IsTraceDual (boxGen β κ H hH F) (boxPreGen β κ H hH F) := by
  intro ρ A
  let U := hH.eigenvectorUnitary
  rw [← basisChange_trace U (boxPreGen β κ H hH F ρ * A),
    ← basisChange_trace U (ρ * boxGen β κ H hH F A), map_mul, map_mul,
    boxPreGen_basis, boxGen_basis]
  exact energyGen_dual β κ hH.eigenvalues (fun a => basisChange U (F a)) _ _

theorem boxGen_one : boxGen β κ H hH F 1 = 0 := by
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  rw [boxGen_basis, map_one, map_zero, energyGen_one]

end StationaryStates.Common
