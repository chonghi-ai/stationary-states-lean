import StationaryStates.Common.L2Evolution
import StationaryStates.Common.SamplerBudget

/-! Real-time averages and the actual filtered jumps in the matrix operator norm. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem boxAverage_norm_le (H : Obs ι) (hH : H.IsHermitian) (φ : ℝ → ℂ)
    (hφ : Integrable φ volume) (A : Obs ι) :
    ‖boxAverage H φ A‖ ≤ kernelMass φ * ‖A‖ := by
  have hi := obs_l2_integrable (boxEvolution_weighted_integrable H hH φ hφ A)
  calc
    _ ≤ ∫ t, ‖φ t • boxEvolution H t A‖ :=
      norm_obs_integral_le (fun t => φ t • boxEvolution H t A)
    _ ≤ ∫ t, ‖φ t‖ * ‖A‖ :=
      integral_mono hi.norm (hφ.norm.mul_const _) (fun t => by
        simp only [norm_smul, boxEvolution_norm H hH, le_refl])
    _ = _ := by rw [integral_mul_const, kernelMass]

theorem boxJump_norm_le (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)
    (s : ℝ) (A : Obs ι) :
    ‖boxJump β κ s H A‖ ≤ kernelMass (fKernel β κ) * ‖A‖ := by
  rw [boxJump, boxEvolution_norm H hH]
  exact boxAverage_norm_le H hH _ (fKernel_integrable β κ hκ) A

end StationaryStates.Common
