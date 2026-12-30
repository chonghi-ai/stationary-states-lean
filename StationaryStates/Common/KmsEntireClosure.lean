import StationaryStates.Common.KmsEntireFourier

/-! The Gaussian Tauberian step for physical spins. Apply the detection
lemma to the quotient by the closed linear space, and transport the
involution through the unmodulated Gaussian. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology MeasureTheory

variable {E : Type} [CStarAlgebra E] {τ : E → ℝ → E} (h : ThermalAction τ)

include h in
theorem gaussian_translates_closure {κ : ℝ} (hκ : 0 < κ) (Y : E) (D : Submodule ℂ E)
    (hd : ∀ r : ℝ, τ (flowFilter τ (fKernel 0 κ) Y) r ∈ D) :
    Y ∈ closure (D : Set E) := by
  let Q := D.topologicalClosure
  letI : IsClosed (Q : Set E) := D.isClosed_topologicalClosure
  let L : E →L[ℂ] E ⧸ Q := ⟨Q.mkQ, Q.isOpenQuotientMap_mkQ.continuous⟩
  change Y ∈ Q
  apply (Submodule.Quotient.mk_eq_zero Q).mp
  refine gaussian_translates_detect h L hκ Y (fun r => ?_)
  exact (Submodule.Quotient.mk_eq_zero Q).mpr (subset_closure (hd r))

include h in
theorem flowFilter_star (φ : ℝ → ℂ) (hφ : Integrable φ volume) (A : E) :
    star (flowFilter τ φ A) = flowFilter τ (fun t => star (φ t)) (star A) := by
  let L : E →L[ℝ] E := (starL' ℝ).toContinuousLinearMap
  change L (flowFilter τ φ A) = _
  rw [flowFilter, flowFilter, ← L.integral_comp_comm (flowFilter_integrable τ h.1 h.2.1 φ hφ A)]
  apply integral_congr_ae
  filter_upwards with t
  obtain ⟨U, hU⟩ := h.2.2.2.2 t
  change star (φ t • τ A t) = star (φ t) • τ (star A) t
  rw [star_smul, ← hU, ← hU, map_star]

include h in
theorem gaussianFilter_selfadjoint {κ : ℝ} (hκ : 0 < κ) {Y : E} (hY : star Y = Y) :
    star (flowFilter τ (fKernel 0 κ) Y) = flowFilter τ (fKernel 0 κ) Y := by
  rw [flowFilter_star h _ (fKernel_integrable _ _ hκ), hY]
  have he : (fun t => star (fKernel 0 κ t)) = fKernel 0 κ := by
    funext t
    simp [fKernel, gaussianKernel, ← Complex.exp_conj, map_ofNat]
  rw [he]

end StationaryStates.Common
