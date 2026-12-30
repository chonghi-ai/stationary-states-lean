import StationaryStates.Common.OrbitGaussianEnergy

/-! A Gaussian KMS test for every finite Gibbs matrix, and the filter
identity associated with a given pair satisfying Gibbs balance. -/
noncomputable section
namespace StationaryStates.Common
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
include hκ

theorem boxGaussian_balance (B : Obs ι) :
    boxAverage H (fKernel (4*β) κ) B * (boxGibbs β H hH).mat =
      (boxGibbs β H hH).mat * boxAverage H (fKernel 0 κ) B := by
  apply (show Function.Injective (basisChange hH.eigenvectorUnitary) from
    (basisChange hH.eigenvectorUnitary).injective)
  rw [map_mul, map_mul, boxGibbs_basis,
    boxAverage_spectral H hH _ (fKernel_integrable _ _ hκ),
    boxAverage_spectral H hH _ (fKernel_integrable _ _ hκ)]
  exact energyGaussian_balance β κ hκ _ _

theorem boxGaussianKMS (A B : Obs ι) :
    ((boxGibbs β H hH).mat * (A * boxAverage H (fKernel (4*β) κ) B)).trace =
      ((boxGibbs β H hH).mat * (boxAverage H (fKernel 0 κ) B * A)).trace := by
  rw [← mul_assoc, trace_mul_comm, ← mul_assoc, boxGaussian_balance β κ hκ H hH, mul_assoc]

theorem boxGaussian_pair (Y L : Obs ι)
    (hp : (boxGibbs β H hH).mat * Y = L * (boxGibbs β H hH).mat) :
    boxAverage H (fKernel (4*β) κ) Y = boxAverage H (fKernel 0 κ) L := by
  apply (show Function.Injective (basisChange hH.eigenvectorUnitary) from
    (basisChange hH.eigenvectorUnitary).injective)
  rw [boxAverage_spectral H hH _ (fKernel_integrable _ _ hκ),
    boxAverage_spectral H hH _ (fKernel_integrable _ _ hκ)]
  apply energyGaussian_pair β κ hκ
  have he := congrArg (basisChange hH.eigenvectorUnitary) hp
  rwa [map_mul, map_mul, boxGibbs_basis] at he

end StationaryStates.Common
