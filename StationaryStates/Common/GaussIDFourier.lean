import StationaryStates.Common.GaussIDWeights

/-! B L1667–1670, 1737. The normalized modulated Gaussian in the original
Hamiltonian and its exact jump matrix in an arbitrary energy basis. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory

open Matrix
open scoped Matrix.Norms.Elementwise

def litWindow (b t : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (2 / Real.pi)) / Real.sqrt b * Real.exp (-(t ^ 2) / b ^ 2)

def litKernel (b ω t : ℝ) : ℂ :=
  ((litWindow b t / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (t : ℂ) * ((-ω : ℝ) : ℂ))

theorem litWindow_normalized {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ((litWindow b t / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) =
      (litHat b 0 : ℂ) * fKernel 0 (Real.sqrt 2 / b) t := by
  have hf : Real.sqrt (b / 2) * (Real.sqrt 2 / b) = (Real.sqrt b)⁻¹ := by
    rw [Real.sqrt_div hb.le]
    field_simp
    rw [Real.sq_sqrt hb.le]
  have he : -((Real.sqrt 2 / b * t) ^ 2) / 2 = -(t ^ 2) / b ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  simp only [litHat, fKernel, gaussianKernel, litWindow, he, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_div, Real.exp_zero, Complex.ofReal_one,
    Complex.ofReal_zero, Complex.exp_zero, one_mul, mul_one, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc, mul_assoc _ (Real.sqrt (b / 2)), hf]
  ring

theorem litKernel_integrable {b : ℝ} (hb : 0 < b) (ω : ℝ) :
    Integrable (litKernel b ω) volume := by
  unfold litKernel
  simp_rw [litWindow_normalized hb]
  exact kernelPhase_integrable _ ((fKernel_integrable 0 (Real.sqrt 2 / b)
    (by positivity)).const_mul _) _

theorem litKernel_fourier {b : ℝ} (hb : 0 < b) (ω ν : ℝ) :
    kernelHat (litKernel b ω) ν = (litHat b (ω - ν) : ℂ) := by
  have he : -( (ν - ω) ^ 2) / (2 * (Real.sqrt 2 / b) ^ 2) =
      -(b ^ 2) * (ω - ν) ^ 2 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    field_simp
    ring
  calc
    _ = (litHat b 0 : ℂ) * kernelHat (fKernel 0 (Real.sqrt 2 / b)) (ν - ω) := by
      rw [kernelHat, kernelHat, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only [litKernel]
      rw [litWindow_normalized hb, mul_assoc, mul_assoc,
        ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, neg_add_eq_sub]
    _ = _ := by
      rw [fKernel_fourier _ _ (by positivity), fHat, he, zero_mul, zero_div, sub_zero,
        ← Complex.ofReal_mul]
      simp [litHat]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def litJump (b ω : ℝ) (H A : Obs ι) : Obs ι :=
  boxAverage H (litKernel b ω) A

theorem litJump_integrable {b : ℝ} (hb : 0 < b) (ω : ℝ) (H : Obs ι)
    (hH : H.IsHermitian) (A : Obs ι) :
    Integrable (fun t => litKernel b ω t • boxEvolution H t A) volume :=
  boxEvolution_weighted_integrable H hH _ (litKernel_integrable hb ω) A

theorem litJump_basis {b : ℝ} (hb : 0 < b) (ω : ℝ) (H : Obs ι)
    (hH : H.IsHermitian) (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ))) (A : Obs ι) :
    basisChange U (litJump b ω H A) =
      energyFilter E (fun ν => (litHat b (ω - ν) : ℂ)) (basisChange U A) := by
  rw [litJump, boxAverage_basis H hH E U hd _ (litKernel_integrable hb ω),
    funext (litKernel_fourier hb ω)]

end StationaryStates.Common
