import StationaryStates.Batch12

/-! Unitary coordinate changes in finite-dimensional Bochner integrals. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Measure ℝ} {f : ℝ → Obs ι}

theorem basisChange_integrable_iff (U : unitary (Obs ι)) :
    Integrable (fun t => basisChange U (f t)) μ ↔ Integrable f μ := by
  let e := (basisChange U).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv
  exact e.integrable_comp_iff (φ := f)

theorem basisChange_integral (U : unitary (Obs ι)) (hf : Integrable f μ) :
    basisChange U (∫ t, f t ∂μ) = ∫ t, basisChange U (f t) ∂μ := by
  let e := ((basisChange U).toAlgEquiv.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  exact (e.integral_comp_comm hf).symm

theorem basisChange_integral_entry (U : unitary (Obs ι)) (hf : Integrable f μ) (i j : ι) :
    basisChange U (∫ t, f t ∂μ) i j = ∫ t, basisChange U (f t) i j ∂μ := by
  rw [basisChange_integral U hf]
  exact obs_integral_entry ((basisChange_integrable_iff U).mpr hf) i j

end StationaryStates.Common
