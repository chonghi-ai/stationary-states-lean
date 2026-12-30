import StationaryStates.Batch52

/-! Kernels for the Lindblad tests of Section 9. At parameter β this is
the positive half-shift. At parameter -β it is the negative half-shift.
The Fourier formula fixes the signs and normalizations. -/
open MeasureTheory
noncomputable section
namespace StationaryStates.Common

def defectWidth (κ : ℝ) : ℝ := κ / Real.sqrt (1 + κ^2)

def defectKernel (β κ r t : ℝ) : ℂ := fKernel (2*β) (defectWidth κ) (t-r)

def defectConstant (β r : ℝ) : ℝ :=
  Real.sqrt (2 * Real.exp (9*β^2/16 + (2*|r|+β)^2/2 - r^2))

theorem defectWidth_pos {κ : ℝ} (hκ : 0 < κ) : 0 < defectWidth κ := by
  unfold defectWidth
  positivity

theorem defectKernel_integrable (β κ r : ℝ) (hκ : 0 < κ) :
    Integrable (defectKernel β κ r) volume :=
  (fKernel_integrable (2*β) _ (defectWidth_pos hκ)).comp_sub_right r

theorem kernelHat_shift (φ : ℝ → ℂ) (r ν : ℝ) :
    kernelHat (fun t => φ (t-r)) ν = kernelHat φ ν * Complex.exp (Complex.I * r * ν) := by
  unfold kernelHat
  rw [← integral_mul_const, ← integral_sub_right_eq_self
    (fun t => φ t * Complex.exp (Complex.I * t * ν) * Complex.exp (Complex.I * r * ν)) r]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [mul_assoc (φ (t-r)), ← Complex.exp_add, Complex.ofReal_sub]
  congr 2
  ring

theorem defectKernel_fourier (β κ r ν : ℝ) (hκ : 0 < κ) :
    kernelHat (defectKernel β κ r) ν =
      ((fHat 0 κ ν * wHat ν * Real.exp (-β*ν/2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * r * ν) := by
  have he : fHat (2*β) (defectWidth κ) ν = fHat 0 κ ν * wHat ν * Real.exp (-β*ν/2) := by
    unfold fHat wHat defectWidth
    rw [div_pow, Real.sq_sqrt (by positivity), ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  exact (kernelHat_shift (fKernel (2*β) (defectWidth κ)) r ν).trans
    (by rw [fKernel_fourier _ _ (defectWidth_pos hκ), he])

end StationaryStates.Common
