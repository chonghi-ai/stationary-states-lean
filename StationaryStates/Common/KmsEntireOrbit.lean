import StationaryStates.Common.KmsEntireBound
import StationaryStates.Common.KmsEntireFlow

/-! A Gaussian-smoothed observable has an entire orbit. The integral
can be differentiated on every complex disk, in the algebra norm. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology MeasureTheory

variable {E : Type} [CStarAlgebra E] {τ : E → ℝ → E} (h : ThermalAction τ)

def entireOrbit (τ : E → ℝ → E) (κ : ℝ) (Y : E) (z : ℂ) : E :=
  flowFilter τ (entireKernel κ z) Y

theorem entireOrbit_zero (κ : ℝ) (Y : E) :
    entireOrbit τ κ Y 0 = flowFilter τ (fKernel 0 κ) Y := by
  have he : entireKernel κ 0 = fKernel 0 κ := by
    funext t
    simpa using entireKernel_real κ 0 t
  rw [entireOrbit, he]

theorem entireOrbit_imaginary (κ β : ℝ) (Y : E) :
    entireOrbit τ κ Y ((β : ℂ) * Complex.I) = flowFilter τ (fKernel (4*β) κ) Y := by
  rw [entireOrbit, funext (entireKernel_imaginary κ β)]

include h in
theorem entireOrbit_real {κ : ℝ} (hκ : 0 < κ) (Y : E) (s : ℝ) :
    entireOrbit τ κ Y s = τ (flowFilter τ (fKernel 0 κ) Y) s := by
  rw [flowFilter_commute h _ (fKernel_integrable 0 κ hκ), entireOrbit, flowFilter, flowFilter,
    ← integral_sub_right_eq_self (fun t => fKernel 0 κ t • τ (τ Y s) t) s]
  apply integral_congr_ae
  filter_upwards with t
  rw [entireKernel_real, ← h.2.2.2.1, sub_add_cancel]

include h in
theorem entireOrbit_differentiable {κ : ℝ} (hκ : 0 < κ) (Y : E) :
    Differentiable ℂ (entireOrbit τ κ Y) := by
  intro z
  let R := ‖z‖ + 1
  let f (w : ℂ) (t : ℝ) := entireKernel κ w t • τ Y t
  let g (w : ℂ) (t : ℝ) :=
    ((κ : ℂ) ^ 2 * ((t : ℂ) - w) * entireKernel κ w t) • τ Y t
  have hi (w : ℂ) : Integrable (f w) volume :=
    flowFilter_integrable τ h.1 h.2.1 _ (entireKernel_integrable hκ w) Y
  have hg : AEStronglyMeasurable (g z) volume := by
    have hc := h.2.1 Y
    exact (show Continuous (g z) by unfold g entireKernel; fun_prop).aestronglyMeasurable
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun w => (hi w).aestronglyMeasurable) (hi z) hg
    (Eventually.of_forall fun t w hw => by
      have hR : ‖w‖ ≤ R := by
        have hw' : dist w z < 1 := hw
        unfold R
        have he := dist_triangle w z 0
        rw [dist_zero_right, dist_zero_right] at he
        linarith only [he, hw']
      dsimp only [g]
      rw [norm_smul, h.1]
      exact mul_le_mul_of_nonneg_right (entireKernel_deriv_bound κ t hR) (norm_nonneg Y))
    ((entireEnvelope_deriv_integrable hκ R).mul_const ‖Y‖)
    (Eventually.of_forall fun t w _ => (entireKernel_deriv κ t w).smul_const (τ Y t))
  exact hd.2.differentiableAt

end StationaryStates.Common
