import StationaryStates.Batch15

/-! Convert matrix-valued Gaussian integrals and their integrability to Lebesgue form. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] (f : ℝ → Obs ι)

omit [Fintype ι] in
/-- The complex scalar used in the manuscript acts by the real Gaussian density. -/
theorem gaussianKernel_smul_eq (s : ℝ) :
    gaussianKernel s • f s = gaussianPDFReal 0 1 s • f s := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, gaussianKernel,
    gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]

theorem gaussianKernel_smul_integrable (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun s => gaussianKernel s • f s) volume := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
  simpa only [gaussianKernel_smul_eq, toReal_gaussianPDF] using hf

theorem gaussianKernel_smul_integral :
    (∫ s : ℝ, gaussianKernel s • f s) = ∫ s, f s ∂gaussianReal 0 1 := by
  simp only [integral_gaussianReal_eq_integral_smul one_ne_zero, gaussianKernel_smul_eq]

end StationaryStates.Common
