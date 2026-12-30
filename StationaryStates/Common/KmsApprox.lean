import StationaryStates.Common.KmsGaussian

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory
variable {E : Type} [CStarAlgebra E] {τ : E → ℝ → E}

theorem flowFilter_rescale (A : E) {κ : ℝ} (hκ : 0 < κ) :
    flowFilter τ (fKernel 0 κ) A = ∫ t : ℝ, gaussianKernel t • τ A (t / κ) := by
  let g := fun t : ℝ => gaussianKernel t • τ A (t/κ)
  calc
    _ = κ • ∫ t : ℝ, g (κ*t) := by
      rw [flowFilter,← integral_smul]
      apply integral_congr_ae
      refine Eventually.of_forall fun t => ?_
      simp only [g,fKernel,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
        zero_div,Real.exp_zero,Complex.ofReal_one,one_mul,Complex.ofReal_zero,
        Complex.exp_zero,mul_one,mul_div_cancel_left₀ t hκ.ne',mul_smul,Complex.coe_smul]
    _ = _ := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hκ),
        smul_smul,mul_inv_cancel₀ hκ.ne',one_smul]

theorem flowFilter_approx (h : ThermalAction τ) (A : E) :
    Tendsto (fun κ : ℝ => flowFilter τ (fKernel 0 κ) A) atTop (𝓝 A) := by
  have ht (t : ℝ) : Tendsto (fun κ : ℝ => τ A (t/κ)) atTop (𝓝 A) := by
    have hd : Tendsto (fun κ : ℝ => t/κ) atTop (𝓝 0) := (tendsto_const_nhds (x := t)).div_atTop tendsto_id
    have hs := ((h.2.1 A).tendsto 0).comp hd
    rw [h.2.2.1] at hs
    exact hs
  have hi := weighted_tendsto (U := fun κ t : ℝ => τ A (t/κ)) (u := fun _ => A)
    gaussianKernel gaussianKernel_integrable (fun κ => (h.2.1 A).comp (continuous_id.div_const κ))
    (B := ‖A‖) (Eventually.of_forall fun _ t => (h.1 A _).le) ht
  have he : (∫ t : ℝ, gaussianKernel t • A) = A := by
    have hg : (∫ t : ℝ, gaussianKernel t) = 1 := by simpa [wHat] using gaussianKernel_fourier 0
    rw [integral_smul_const,hg,one_smul]
  rw [he] at hi
  exact hi.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hk =>
    (flowFilter_rescale (τ := τ) A hk).symm)

end StationaryStates.Common
