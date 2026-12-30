import StationaryStates.Batch42

/-! Exponential moments of the scalar kernels in the time variable. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory

def tiltedMass (φ : ℝ → ℂ) (b : ℝ) : ℝ :=
  ∫ t, ‖φ t‖ * Real.exp (b * |t|)

def HasTilt (φ : ℝ → ℂ) (b : ℝ) : Prop :=
  Integrable (fun t => ‖φ t‖ * Real.exp (b * |t|)) volume

theorem tiltedMass_nonneg (φ : ℝ → ℂ) (b : ℝ) :
    0 ≤ tiltedMass φ b :=
  integral_nonneg (fun t => mul_nonneg (norm_nonneg (φ t)) (Real.exp_pos _).le)

end StationaryStates.Common
