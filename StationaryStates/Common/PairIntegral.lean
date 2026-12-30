import StationaryStates.Batch09

/-! Transport through finite-dimensional Bochner integrals. The first slot of
the KMS form is conjugate linear, so its transport uses complex conjugation. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Measure ℝ} {f : ℝ → Obs ι}

theorem trace_integral_mul (hf : Integrable f μ) (A : Obs ι) :
    ((∫ s, f s ∂μ) * A).trace = ∫ s, (f s * A).trace ∂μ := by
  let e := ((Matrix.traceLinearMap ι ℝ ℂ).comp
    (LinearMap.mulRight ℝ A)).toContinuousLinearMap
  exact (e.integral_comp_comm hf).symm

theorem trace_mul_integral (hf : Integrable f μ) (A : Obs ι) :
    (A * (∫ s, f s ∂μ)).trace = ∫ s, (A * f s).trace ∂μ := by
  let e := ((Matrix.traceLinearMap ι ℝ ℂ).comp
    (LinearMap.mulLeft ℝ A)).toContinuousLinearMap
  exact (e.integral_comp_comm hf).symm

theorem sandwich_integral (hf : Integrable f μ) (S : Obs ι) :
    S * (∫ s, f s ∂μ) * S = ∫ s, S * f s * S ∂μ := by
  let e := ((LinearMap.mulRight ℝ S).comp (LinearMap.mulLeft ℝ S)).toContinuousLinearMap
  exact (e.integral_comp_comm hf).symm

theorem kmsForm_integral_right (hf : Integrable f μ) (γ : Density ι) (A : Obs ι) :
    kmsForm γ A (∫ s, f s ∂μ) = ∫ s, kmsForm γ A (f s) ∂μ := by
  let S := CFC.sqrt γ.mat
  let t := (LinearMap.mulRight ℝ S).comp (LinearMap.mulLeft ℝ S)
  let e := ((Matrix.traceLinearMap ι ℝ ℂ).comp
    ((LinearMap.mulLeft ℝ Aᴴ).comp t)).toContinuousLinearMap
  exact (e.integral_comp_comm hf).symm

theorem kmsForm_integral_left (hf : Integrable f μ) (γ : Density ι) (A : Obs ι) :
    kmsForm γ (∫ s, f s ∂μ) A = ∫ s, kmsForm γ (f s) A ∂μ := by
  rw [← kmsForm_conj γ A, kmsForm_integral_right hf]
  simp_rw [← kmsForm_conj γ A, Complex.star_def]
  exact integral_conj.symm

end StationaryStates.Common
