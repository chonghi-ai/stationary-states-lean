import StationaryStates.Common.KmsEntireOrbit

/-! The identity theorem identifies two entire continuations. Thus for
an entire observable the imaginary time may be taken before smoothing. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology MeasureTheory

variable {E : Type} [CStarAlgebra E] {τ : E → ℝ → E} (h : ThermalAction τ)

theorem entire_eq_of_real {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f g : ℂ → V} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hr : ∀ t : ℝ, f t = g t) : f = g := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr ht
  exact AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) (ht.frequently (Frequently.of_forall hr))

include h in
theorem entireOrbit_eq {κ : ℝ} (hκ : 0 < κ) (F : ℂ → E) (hf : Differentiable ℂ F)
    (hr : ∀ t : ℝ, τ (F 0) t = F t) (z : ℂ) :
    entireOrbit τ κ (F 0) z = flowFilter τ (fKernel 0 κ) (F z) := by
  let L := h.flowFilterCLM (fKernel 0 κ) (fKernel_integrable 0 κ hκ)
  have he : entireOrbit τ κ (F 0) = L ∘ F := by
    refine entire_eq_of_real (entireOrbit_differentiable h hκ (F 0))
      (L.differentiable.comp hf) (fun t => ?_)
    rw [entireOrbit_real h hκ, flowFilter_commute h _ (fKernel_integrable 0 κ hκ), hr]
    rfl
  exact congrFun he z

include h in
theorem flowFilter_entire {κ : ℝ} (hκ : 0 < κ) (F : ℂ → E) (hf : Differentiable ℂ F)
    (hr : ∀ t : ℝ, τ (F 0) t = F t) (β : ℝ) :
    flowFilter τ (fKernel (4*β) κ) (F 0) =
      flowFilter τ (fKernel 0 κ) (F ((β : ℂ) * Complex.I)) := by
  rw [← entireOrbit_imaginary, entireOrbit_eq h hκ F hf hr]

end StationaryStates.Common
