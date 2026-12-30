import StationaryStates.Common.KmsEntireAlgebra

/-! Real translates of an entire vector and integration of the KMS
identity along the real orbit. No imaginary-time operator on all of E. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology MeasureTheory

variable {E : Type} [CStarAlgebra E] {τ : E → ℝ → E} (h : ThermalAction τ)

include h in
theorem entireOrbit_translate {B : E} {F : ℂ → E}
    (hf : Differentiable ℂ F) (hr : ∀ t : ℝ, τ B t = F t) (z : ℂ) (s : ℝ) :
    τ (F z) s = F (z + s) := by
  obtain ⟨L, hL⟩ := h.linear s
  have he : L ∘ F = fun w : ℂ => F (w + s) := by
    refine entire_eq_of_real (L.differentiable.comp hf)
      (hf.comp (differentiable_id.add_const _)) (fun t => ?_)
    rw [Function.comp_apply, hL, ← hr, ← h.2.2.2.1, hr, Complex.ofReal_add, add_comm]
  rw [← hL]
  exact congrFun he z

include h in
theorem entireOrbit_translate_unique {B : E} {F G : ℂ → E}
    (hf : Differentiable ℂ F) (hr : ∀ t : ℝ, τ B t = F t)
    (s : ℝ) (hg : Differentiable ℂ G) (hs : ∀ t : ℝ, τ (τ B s) t = G t) (z : ℂ) :
    G z = τ (F z) s := by
  rw [entireOrbit_translate h hf hr]
  have he : G = fun w : ℂ => F (w + s) := by
    refine entire_eq_of_real hg (hf.comp (differentiable_id.add_const _)) (fun t => ?_)
    rw [← hs, ← h.2.2.2.1, hr, Complex.ofReal_add]
  exact congrFun he z

include h in
theorem flowFilter_pair_of_orbit (ω : E →L[ℂ] ℂ) (A B D : E)
    (hp : ∀ t : ℝ, ω (A * τ D t) = ω (τ B t * A))
    (φ : ℝ → ℂ) (hφ : Integrable φ volume) :
    ω (A * flowFilter τ φ D) = ω (flowFilter τ φ B * A) := by
  let L := ω.comp (ContinuousLinearMap.mul ℂ E A)
  let R := ω.comp ((ContinuousLinearMap.mul ℂ E).flip A)
  change L (flowFilter τ φ D) = R (flowFilter τ φ B)
  have hi := flowFilter_integrable τ h.1 h.2.1 φ hφ
  rw [flowFilter, flowFilter, ← L.integral_comp_comm (hi D), ← R.integral_comp_comm (hi B)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul, map_smul]
  exact congrArg (fun c : ℂ => φ t • c) (hp t)

end StationaryStates.Common
