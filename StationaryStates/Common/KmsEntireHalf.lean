import StationaryStates.Common.KmsEntireClosure
import StationaryStates.Common.KmsEntireDomain
import StationaryStates.Common.OrbitTestKernel

/-! A §6 Step 3. For the Gaussian smoothing with width defectWidth κ
the half-shift identity holds on every real translate. The identity theorem
then permits a further imaginary half-shift directly. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology MeasureTheory

variable {E : Type} [CStarAlgebra E] {τ : E → ℝ → E} (h : ThermalAction τ)

variable {β : ℝ} {ω : E →L[ℂ] ℂ} {A B : E}

theorem defectKernel_entire (β κ r : ℝ) :
    defectKernel β κ r = entireKernel (defectWidth κ)
      ((r : ℂ) + ((β / 2 : ℝ) : ℂ) * Complex.I) := by
  funext t
  rw [defectKernel, show 2*β = 4*(β/2) by ring, ← entireKernel_imaginary]
  rw [entireKernel, entireKernel, Complex.ofReal_sub, sub_add_eq_sub_sub]

theorem kms_identity_of_half (F : ℂ → E) (hf : Differentiable ℂ F)
    (hh : ∀ (r : ℝ) (C : E), ω (C * F ((r : ℂ) + ((β/2 : ℝ) : ℂ) * Complex.I)) =
      ω (F ((r : ℂ) + ((-β/2 : ℝ) : ℂ) * Complex.I) * C))
    (z : ℂ) (C : E) :
    ω (C * F (z + (β : ℂ) * Complex.I)) = ω (F z * C) := by
  let u := ((β/2 : ℝ) : ℂ) * Complex.I
  let v := ((-β/2 : ℝ) : ℂ) * Complex.I
  have he : (fun w : ℂ => ω (C * F (w + u))) = (fun w : ℂ => ω (F (w + v) * C)) := by
    apply entire_eq_of_real
    · exact ω.differentiable.comp ((differentiable_const C).mul
        (hf.comp (differentiable_id.add_const u)))
    · exact ω.differentiable.comp ((hf.comp (differentiable_id.add_const v)).mul
        (differentiable_const C))
    · exact fun r => hh r C
  have ht := congrFun he (z + u)
  have hu : z + u + u = z + (β : ℂ) * Complex.I := by
    unfold u
    push_cast
    ring
  have hv : z + u + v = z := by
    unfold u v
    push_cast
    ring
  simpa only [hu, hv] using ht

include h in
theorem kmsVector_of_half {κ : ℝ} (hκ : 0 < κ) (Y : E)
    (hh : ∀ (r : ℝ) (C : E), ω (C * flowFilter τ (defectKernel β κ r) Y) =
      ω (flowFilter τ (defectKernel (-β) κ r) Y * C)) :
    KMSVector β τ ω (flowFilter τ (fKernel 0 (defectWidth κ)) Y) := by
  let F := entireOrbit τ (defectWidth κ) Y
  have hf := entireOrbit_differentiable h (defectWidth_pos hκ) Y
  refine ⟨F, hf, fun t => (entireOrbit_real h (defectWidth_pos hκ) Y t).symm,
    kms_identity_of_half F hf (fun r C => ?_)⟩
  simpa only [defectKernel_entire] using hh r C

include h in
theorem kmsDomain_closure_of_half {κ : ℝ} (hκ : 0 < κ) (Y : E) (hY : star Y = Y)
    (hh : ∀ (r : ℝ) (C : E), ω (C * flowFilter τ (defectKernel β κ r) Y) =
      ω (flowFilter τ (defectKernel (-β) κ r) Y * C)) :
    Y ∈ closure (h.kmsDomain β ω : Set E) := by
  have hv := kmsVector_of_half h hκ Y hh
  have hm : flowFilter τ (fKernel 0 (defectWidth κ)) Y ∈ h.kmsDomain β ω :=
    ⟨hv, by rw [gaussianFilter_selfadjoint h (defectWidth_pos hκ) hY]; exact hv⟩
  exact gaussian_translates_closure h (defectWidth_pos hκ) Y
    (h.kmsDomain β ω).toSubalgebra.toSubmodule (h.kmsDomain_invariant hm)

end StationaryStates.Common
