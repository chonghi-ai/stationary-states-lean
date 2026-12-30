import StationaryStates.Batch12

/-! Lebesgue kernels with the positive Fourier phase used in both papers. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory

def kernelHat (φ : ℝ → ℂ) (ν : ℝ) : ℂ :=
  ∫ t : ℝ, φ t * Complex.exp (Complex.I * (t : ℂ) * (ν : ℂ))

/-- A scalar L¹ bound for every energy gap, including zero. -/
theorem kernelPhase_integrable (φ : ℝ → ℂ) (hφ : Integrable φ volume) (ν : ℝ) :
    Integrable (fun t : ℝ => φ t * Complex.exp (Complex.I * (t : ℂ) * (ν : ℂ))) volume := by
  refine hφ.norm.mono' (hφ.aestronglyMeasurable.mul (by fun_prop))
    (Filter.Eventually.of_forall ?_)
  intro t
  rw [norm_mul, mul_assoc Complex.I, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal, mul_one]

end StationaryStates.Common
