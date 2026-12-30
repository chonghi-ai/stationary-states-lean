import StationaryStates.Common.KmsEntireDense

/-! A §6 Step 3. Gaussian translates detect an observable. Analytic
continuation of the translates gives every Fourier coefficient of the
Gaussian-weighted orbit. Fourier inversion is only needed when that
transform vanishes, so its integrability is automatic. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology MeasureTheory

variable {E : Type} [CStarAlgebra E] {τ : E → ℝ → E} (h : ThermalAction τ)

open scoped FourierTransform

theorem entireKernel_fourier_phase {κ : ℝ} (hκ : 0 < κ) (w t : ℝ) :
    let u : ℝ := -2 * Real.pi * w / κ ^ 2
    entireKernel κ ((u : ℂ) * Complex.I) t =
      (Real.exp (κ ^ 2 * u ^ 2 / 2) : ℂ) *
        (Complex.exp (((-2 * Real.pi * t * w : ℝ) : ℂ) * Complex.I) * fKernel 0 κ t) := by
  intro u
  have he : κ ^ 2 * (4*u) ^ 2 / 32 = κ ^ 2 * u ^ 2 / 2 := by ring
  have hi : t * (κ ^ 2 * (4*u) / 4) = -2 * Real.pi * t * w := by
    unfold u
    field_simp
  rw [entireKernel_imaginary, fKernel, he, mul_assoc Complex.I, ← Complex.ofReal_mul t, hi,
    mul_comm Complex.I]
  simp only [fKernel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, Real.exp_zero, Complex.ofReal_one, Complex.ofReal_zero, Complex.exp_zero,
    one_mul, mul_one]
  ring

theorem fKernel_zero_ne {κ : ℝ} (hκ : 0 < κ) : fKernel 0 κ 0 ≠ 0 := by
  rw [fKernel, gaussianKernel]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (Complex.ofReal_ne_zero.mpr hκ.ne'))
    (Complex.ofReal_ne_zero.mpr (by positivity))) (Complex.exp_ne_zero _)

include h in
theorem gaussian_translates_detect {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (L : E →L[ℂ] V)
    {κ : ℝ} (hκ : 0 < κ) (Y : E)
    (hz : ∀ r : ℝ, L (τ (flowFilter τ (fKernel 0 κ) Y) r) = 0) :
    L Y = 0 := by
  have he : L ∘ entireOrbit τ κ Y = fun _ => 0 := by
    refine entire_eq_of_real (L.differentiable.comp (entireOrbit_differentiable h hκ Y))
      (differentiable_const 0) (fun t => ?_)
    rw [Function.comp_apply, entireOrbit_real h hκ, hz]
  let g (t : ℝ) := L (fKernel 0 κ t • τ Y t)
  have hi : Integrable g volume := L.integrable_comp
    (flowFilter_integrable τ h.1 h.2.1 _ (fKernel_integrable 0 κ hκ) Y)
  have hc : Continuous g := by
    have ht := h.2.1 Y
    unfold g fKernel gaussianKernel
    fun_prop
  have hg : 𝓕 g = 0 := by
    funext w
    let u : ℝ := -2 * Real.pi * w / κ ^ 2
    let z := (u : ℂ) * Complex.I
    let c := (Real.exp (κ ^ 2 * u ^ 2 / 2) : ℂ)
    have hn : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hd : L (entireOrbit τ κ Y z) = 0 := congrFun he z
    rw [entireOrbit, flowFilter, ← L.integral_comp_comm
      (flowFilter_integrable τ h.1 h.2.1 _ (entireKernel_integrable hκ z) Y)] at hd
    change 𝓕 g w = 0
    suffices c • 𝓕 g w = 0 from (smul_eq_zero.mp this).resolve_left hn
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_smul, ← hd]
    apply integral_congr_ae
    filter_upwards with t
    have hf : entireKernel κ z t =
        c * (Complex.exp (((-2 * Real.pi * t * w : ℝ) : ℂ) * Complex.I) * fKernel 0 κ t) :=
      entireKernel_fourier_phase hκ w t
    simp only [g, hf, map_smul, mul_smul]
  have hi' : Integrable (𝓕 g) volume := by rw [hg]; exact integrable_zero _ _ _
  have h0 := hi.fourierInv_fourier_eq hi' (hc.continuousAt (x := 0))
  rw [hg, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h0
  simp only [Pi.zero_apply, smul_zero, integral_zero, g, h.2.2.1, map_smul] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (fKernel_zero_ne hκ)

end StationaryStates.Common
