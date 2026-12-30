import StationaryStates.Common.UnitaryBasis
import StationaryStates.Common.ThermalExp

/-! A finite Hermitian Hamiltonian and its actual trace-normalized Gibbs
matrix. The chosen spectral theorem supplies a frame even at degeneracies. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- No diagonalization data are required from the caller. -/
theorem box_spectral (H : Obs ι) (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Obs ι) *
      diagonal (fun i => (hH.eigenvalues i : ℂ)) * (hH.eigenvectorUnitary : Obs ι)ᴴ :=
  hH.spectral_theorem

theorem box_diagonal (H : Obs ι) (hH : H.IsHermitian) :
    basisChange hH.eigenvectorUnitary H = diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
  have hs : H = (basisChange hH.eigenvectorUnitary).symm
      (diagonal (fun i => (hH.eigenvalues i : ℂ))) := box_spectral H hH
  exact (congrArg (basisChange hH.eigenvectorUnitary) hs).trans
    ((basisChange hH.eigenvectorUnitary).apply_symm_apply _)

/-- The ordinary trace, with no dimension factor. -/
theorem thermalTrace_eq (β : ℝ) (H : Obs ι) (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ))) :
    (NormedSpace.exp ((-(β : ℂ)) • H)).trace = (gibbsZ β E : ℂ) := by
  rw [← basisChange_trace U, basisChange_apply, thermalExp_diagonal β H E U hd,
    Matrix.trace_diagonal, gibbsZ, Complex.ofReal_sum]

variable [Nonempty ι]

theorem thermalTrace_ne_zero (β : ℝ) (H : Obs ι) (hH : H.IsHermitian) :
    (NormedSpace.exp ((-(β : ℂ)) • H)).trace ≠ 0 := by
  rw [thermalTrace_eq β H _ _ (box_diagonal H hH)]
  exact Complex.ofReal_ne_zero.mpr (gibbsZ_pos β hH.eigenvalues).ne'

/-- The matrix quotient is expressed by multiplication by a scalar inverse. -/
def thermalDensity (β : ℝ) (H : Obs ι) : Obs ι :=
  let T := NormedSpace.exp ((-(β : ℂ)) • H)
  T.trace⁻¹ • T

theorem thermalDensity_basis (β : ℝ) (H : Obs ι) (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ))) :
    basisChange U (thermalDensity β H) = (energyGibbs β E).mat := by
  unfold thermalDensity
  dsimp only
  rw [map_smul, thermalTrace_eq β H E U hd, basisChange_apply, thermalExp_diagonal β H E U hd,
    ← Matrix.diagonal_smul]
  change diagonal _ = diagonal _
  apply congrArg diagonal
  funext i
  rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_div, div_eq_mul_inv, mul_comm]

/-- Gibbs density in the original matrix coordinates. -/
def boxGibbs (β : ℝ) (H : Obs ι) (hH : H.IsHermitian) : Density ι where
  mat := thermalDensity β H
  positive := by
    let U := hH.eigenvectorUnitary
    have h := thermalDensity_basis β H hH.eigenvalues U (box_diagonal H hH)
    rw [← (basisChange U).symm_apply_apply (thermalDensity β H), h, basisChange_symm_apply]
    exact (energyGibbs β hH.eigenvalues).positive.mul_mul_conjTranspose_same _
  normalized := by
    rw [← basisChange_trace hH.eigenvectorUnitary, thermalDensity_basis β H _ _ (box_diagonal H hH)]
    exact (energyGibbs β hH.eigenvalues).normalized

theorem boxGibbs_mat (β : ℝ) (H : Obs ι) (hH : H.IsHermitian) :
    (boxGibbs β H hH).mat = (NormedSpace.exp ((-(β : ℂ)) • H)).trace⁻¹ •
      NormedSpace.exp ((-(β : ℂ)) • H) := rfl

theorem boxGibbs_basis (β : ℝ) (H : Obs ι) (hH : H.IsHermitian) :
    basisChange hH.eigenvectorUnitary (boxGibbs β H hH).mat =
      (energyGibbs β hH.eigenvalues).mat :=
  thermalDensity_basis β H _ _ (box_diagonal H hH)

theorem boxGibbs_sqrt_basis (β : ℝ) (H : Obs ι) (hH : H.IsHermitian) :
    basisChange hH.eigenvectorUnitary (CFC.sqrt (boxGibbs β H hH).mat) =
      CFC.sqrt (energyGibbs β hH.eigenvalues).mat := by
  rw [basisChange_sqrt _ (boxGibbs β H hH).positive, boxGibbs_basis]

end StationaryStates.Common
