import StationaryStates.Common.KmsGaussian

/-! A norm-preserving thermal group acts by continuous linear maps.
Its L¹ filters are bounded complex linear maps commuting with every real time. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology MeasureTheory

variable {E : Type} [CStarAlgebra E] {τ : E → ℝ → E} (h : ThermalAction τ)

theorem ThermalAction.linear (h : ThermalAction τ) (s : ℝ) :
    ∃ L : E →L[ℂ] E, ∀ A, L A = τ A s := by
  obtain ⟨U, hU⟩ := h.2.2.2.2 s
  refine ⟨U.toAlgEquiv.toLinearEquiv.toLinearMap.mkContinuous 1 ?_, hU⟩
  intro A
  change ‖U A‖ ≤ 1 * ‖A‖
  rw [hU, h.1, one_mul]

def ThermalAction.flowFilterCLM (h : ThermalAction τ) (φ : ℝ → ℂ) (hφ : Integrable φ volume) :
    E →L[ℂ] E := by
  have hi := flowFilter_integrable τ h.1 h.2.1 φ hφ
  let L : E →ₗ[ℂ] E :=
    { toFun := flowFilter τ φ
      map_add' := by
        intro A B
        unfold flowFilter
        rw [← integral_add (hi A) (hi B)]
        apply integral_congr_ae
        filter_upwards with t
        obtain ⟨U, hU⟩ := h.linear t
        rw [← hU, ← hU, ← hU, map_add, smul_add]
      map_smul' := by
        intro c A
        unfold flowFilter
        rw [RingHom.id_apply, ← integral_smul]
        apply integral_congr_ae
        filter_upwards with t
        obtain ⟨U, hU⟩ := h.linear t
        rw [← hU, ← hU, map_smul, smul_comm] }
  exact L.mkContinuous (kernelMass φ) (flowFilter_norm τ h.1 φ hφ)

theorem ThermalAction.flowFilterCLM_apply (φ : ℝ → ℂ) (hφ : Integrable φ volume) (A : E) :
    h.flowFilterCLM φ hφ A = flowFilter τ φ A := rfl

include h in
theorem flowFilter_commute (φ : ℝ → ℂ) (hφ : Integrable φ volume) (A : E) (s : ℝ) :
    τ (flowFilter τ φ A) s = flowFilter τ φ (τ A s) := by
  obtain ⟨L, hL⟩ := h.linear s
  rw [← hL, flowFilter, flowFilter, ← L.integral_comp_comm
    (flowFilter_integrable τ h.1 h.2.1 φ hφ A)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul, hL, ← h.2.2.2.1, ← h.2.2.2.1, add_comm]

end StationaryStates.Common
