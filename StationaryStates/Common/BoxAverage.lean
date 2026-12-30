import StationaryStates.Common.RealFlow
import StationaryStates.Common.BasisIntegral
import StationaryStates.Common.KernelSymbol
import StationaryStates.Common.GaussianKernel

/-! A basis-free Lebesgue integral and its energy-gap multiplier. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def boxAverage (H : Obs ι) (φ : ℝ → ℂ) (A : Obs ι) : Obs ι :=
  ∫ t : ℝ, φ t • boxEvolution H t A

/-- In the frame supplied by the spectral theorem every entry is an L¹
function times a fixed scalar. Transfer integrability back to the original frame. -/
theorem boxEvolution_weighted_integrable (H : Obs ι) (hH : H.IsHermitian)
    (φ : ℝ → ℂ) (hφ : Integrable φ volume) (A : Obs ι) :
    Integrable (fun t => φ t • boxEvolution H t A) volume := by
  apply (basisChange_integrable_iff hH.eigenvectorUnitary).mp
  apply obs_integrable
  intro i j
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul,
    boxEvolution_entry H _ _ (box_diagonal H hH), ← mul_assoc]
  exact (kernelPhase_integrable φ hφ (hH.eigenvalues i - hH.eigenvalues j)).mul_const _

/-- The diagonalizing frame here need not be the one used for integrability. -/
theorem boxAverage_basis (H : Obs ι) (hH : H.IsHermitian) (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ)))
    (φ : ℝ → ℂ) (hφ : Integrable φ volume) (A : Obs ι) :
    basisChange U (boxAverage H φ A) = energyFilter E (kernelHat φ) (basisChange U A) := by
  apply Matrix.ext
  intro i j
  rw [boxAverage, basisChange_integral_entry U (boxEvolution_weighted_integrable H hH φ hφ A)]
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul, boxEvolution_entry H E U hd,
    energyFilter, Matrix.of_apply, kernelHat, ← mul_assoc, integral_mul_const]

theorem boxAverage_spectral (H : Obs ι) (hH : H.IsHermitian)
    (φ : ℝ → ℂ) (hφ : Integrable φ volume) (A : Obs ι) :
    basisChange hH.eigenvectorUnitary (boxAverage H φ A) =
      energyFilter hH.eigenvalues (kernelHat φ) (basisChange hH.eigenvectorUnitary A) :=
  boxAverage_basis H hH _ _ (box_diagonal H hH) φ hφ A

/-- Return the multiplier to original coordinates. -/
theorem energyFilter_pullback (H : Obs ι) (hH : H.IsHermitian) (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ)))
    (φ : ℝ → ℂ) (hφ : Integrable φ volume) (A : Obs ι) :
    (basisChange U).symm (energyFilter E (kernelHat φ) (basisChange U A)) = boxAverage H φ A := by
  rw [← boxAverage_basis H hH E U hd φ hφ A, StarAlgEquiv.symm_apply_apply]

/-- No matching of labels or of vectors in a repeated eigenspace is needed. -/
theorem energyFilter_basis_independent (H : Obs ι) (hH : H.IsHermitian)
    (E D : ι → ℝ) (U V : unitary (Obs ι))
    (hU : basisChange U H = diagonal (fun i => (E i : ℂ)))
    (hV : basisChange V H = diagonal (fun i => (D i : ℂ)))
    (φ : ℝ → ℂ) (hφ : Integrable φ volume) (A : Obs ι) :
    (basisChange U).symm (energyFilter E (kernelHat φ) (basisChange U A)) =
      (basisChange V).symm (energyFilter D (kernelHat φ) (basisChange V A)) := by
  rw [energyFilter_pullback H hH E U hU φ hφ, energyFilter_pullback H hH D V hV φ hφ]

theorem boxAverage_gaussian (H : Obs ι) (hH : H.IsHermitian) (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ))) (A : Obs ι) :
    basisChange U (boxAverage H gaussianKernel A) =
      energyFilter E (fun ν => (wHat ν : ℂ)) (basisChange U A) := by
  have hw : kernelHat gaussianKernel = fun ν => (wHat ν : ℂ) := funext gaussianKernel_fourier
  rw [boxAverage_basis H hH E U hd gaussianKernel gaussianKernel_integrable, hw]

end StationaryStates.Common
