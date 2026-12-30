import StationaryStates.Common.KmsEntireEq
import StationaryStates.Common.KmsApprox

/-! The Gaussian identity and the identity on arbitrary entire orbits
are equivalent for every real inverse temperature. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology MeasureTheory

variable {d q : ℕ} [NeZero q] {β : ℝ} {τ : QuasiLocal d q → ℝ → QuasiLocal d q}
    {ω : QuasiLocal d q →L[ℂ] ℂ} (h : ThermalAction τ)

def EntireKMS (β : ℝ) (τ : QuasiLocal d q → ℝ → QuasiLocal d q)
    (ω : QuasiLocal d q →L[ℂ] ℂ) : Prop :=
  QuasiState ω ∧ ∀ (A : QuasiLocal d q) (F : ℂ → QuasiLocal d q),
    Differentiable ℂ F → (∀ t : ℝ, τ (F 0) t = F t) →
    ω (A * F ((β : ℂ) * Complex.I)) = ω (F 0 * A)

theorem EntireKMS.gaussian (hω : EntireKMS β τ ω) (h : ThermalAction τ) :
    GaussianKMS β τ ω := by
  refine ⟨hω.1, fun κ hκ A B => ?_⟩
  have hr (t : ℝ) : τ (entireOrbit τ κ B 0) t = entireOrbit τ κ B t := by
    rw [entireOrbit_zero, entireOrbit_real h hκ B]
  have hi := hω.2 A (entireOrbit τ κ B) (entireOrbit_differentiable h hκ B) hr
  rwa [entireOrbit_imaginary, entireOrbit_zero] at hi

theorem GaussianKMS.entire (hω : GaussianKMS β τ ω) (h : ThermalAction τ) :
    EntireKMS β τ ω := by
  refine ⟨hω.1, fun A F hf hr => ?_⟩
  let z := (β : ℂ) * Complex.I
  have h₁ := (ω.continuous.tendsto (A * F z)).comp ((flowFilter_approx h (F z)).const_mul A)
  have h₂ := (ω.continuous.tendsto (F 0 * A)).comp ((flowFilter_approx h (F 0)).mul_const A)
  refine tendsto_nhds_unique (h₁.congr' ?_) h₂
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
  change ω (A * flowFilter τ (fKernel 0 κ) (F ((β : ℂ) * Complex.I))) =
    ω (flowFilter τ (fKernel 0 κ) (F 0) * A)
  rw [← flowFilter_entire h hκ F hf hr, hω.2 κ hκ]

include h in
theorem gaussianKMS_iff_entireKMS :
    GaussianKMS β τ ω ↔ EntireKMS β τ ω :=
  ⟨fun hω => hω.entire h, fun hω => hω.gaussian h⟩

end StationaryStates.Common
