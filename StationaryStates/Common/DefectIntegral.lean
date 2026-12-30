import StationaryStates.Batch10

/-! Integrate the four-term product defect before imposing normalization. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {μ : Measure ℝ} {f g h : ℝ → Obs ι}

/-- The adjoint slot is real linear. The fourth term retains the value at the unit. -/
theorem integral_defect (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (A : Obs ι) :
    (∫ s, f s - (g s)ᴴ * A - Aᴴ * g s + Aᴴ * h s * A ∂μ) =
      (∫ s, f s ∂μ) - (∫ s, g s ∂μ)ᴴ * A - Aᴴ * (∫ s, g s ∂μ) + Aᴴ * (∫ s, h s ∂μ) * A := by
  let adj : Obs ι →ₗ[ℝ] Obs ι :=
    { toFun := fun M => Mᴴ
      map_add' := Matrix.conjTranspose_add
      map_smul' := by intro c M; simp [Matrix.conjTranspose_smul] }
  let u := ((LinearMap.mulRight ℝ A).comp adj).toContinuousLinearMap
  let v := (LinearMap.mulLeft ℝ Aᴴ).toContinuousLinearMap
  let w := ((LinearMap.mulRight ℝ A).comp (LinearMap.mulLeft ℝ Aᴴ)).toContinuousLinearMap
  change (∫ s, f s - u (g s) - v (g s) + w (h s) ∂μ) =
    (∫ s, f s ∂μ) - u (∫ s, g s ∂μ) - v (∫ s, g s ∂μ) + w (∫ s, h s ∂μ)
  have hu := u.integrable_comp hg
  have hv := v.integrable_comp hg
  rw [integral_add ((hf.sub' hu).sub' hv) (w.integrable_comp hh),
    integral_sub (hf.sub' hu) hv, integral_sub hf hu,
    u.integral_comp_comm hg, v.integral_comp_comm hg, w.integral_comp_comm hh]

end StationaryStates.Common
