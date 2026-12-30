import StationaryStates.Common.KKernel

/-! Drift of a finite box, defined directly by the time integral of X. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

def boxK (β κ : ℝ) (H : Obs ι) (S : α → Obs ι) : Obs ι :=
  boxAverage H (kKernel β) (boxX β κ H S)

theorem boxK_integrable (β κ : ℝ) (H : Obs ι) (hH : H.IsHermitian) (S : α → Obs ι) :
    Integrable (fun t => kKernel β t • boxEvolution H t (boxX β κ H S)) volume :=
  boxEvolution_weighted_integrable H hH _ (kKernel_integrable β) _

theorem boxK_basis (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (E : ι → ℝ) (U : unitary (Obs ι)) (hd : basisChange U H = diagonal (fun i => (E i : ℂ)))
    (S : α → Obs ι) :
    basisChange U (boxK β κ H S) = energyK β κ E (fun a => basisChange U (S a)) := by
  have hk : kernelHat (kKernel β) = fun ν => (kHat β ν : ℂ) := funext (kKernel_fourier β)
  rw [boxK, boxAverage_basis H hH E U hd _ (kKernel_integrable β), hk,
    boxX_basis β κ hκ H hH E U hd, energyK]

/-- No spectral data or balance identity are required as inputs. -/
theorem boxK_add_adjoint (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (S : α → Obs ι) :
    boxK β κ H S + (boxK β κ H S)ᴴ = boxR β κ H S := by
  apply EquivLike.injective (basisChange hH.eigenvectorUnitary)
  rw [map_add, basisChange_adjoint, boxK_basis β κ hκ H hH _ _ (box_diagonal H hH),
    boxR_basis β κ hκ H hH _ _ (box_diagonal H hH), energyK_add_adjoint]

end StationaryStates.Common
