import StationaryStates.Batch08

/-! Integrability and extraction of entries for the finite matrix integral. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] {μ : Measure ℝ} {f : ℝ → Obs ι}

/-- Assemble the integrable entries in the finite matrix-unit basis. -/
theorem obs_integrable (h : ∀ i j, Integrable (fun s => f s i j) μ) :
    Integrable f μ := by
  classical
  have he : f = fun s => ∑ i, ∑ j, f s i j • (Matrix.single i j 1 : Obs ι) := by
    funext s
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single (f s)
  rw [he]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (h i j).smul_const (Matrix.single i j 1 : Obs ι)

/-- Evaluation is continuous linear, so it commutes with the Bochner integral. -/
theorem obs_integral_entry (hf : Integrable f μ) (i j : ι) :
    (∫ s, f s ∂μ) i j = ∫ s, f s i j ∂μ := by
  let e : Obs ι →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact (e.integral_comp_comm hf).symm

end StationaryStates.Common
