import StationaryStates.Batch52

/-! B, Lemma 8.4. The temperature, width, rate and energy conversion of the
Gaussian sampler. The scalar comparison covers two arbitrary real gaps. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory

def litBeta : ℝ := 2 * Real.sqrt 2

def litKappa : ℝ := 1 / Real.sqrt 2

def litScale (b : ℝ) : ℝ := b / Real.sqrt 8

def litRate : ℝ := Real.exp (-1/4) / Real.sqrt 2

def litHat (b ν : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (2 / Real.pi)) * Real.sqrt (b / 2) * Real.exp (-(b ^ 2) * ν ^ 2 / 4)

def litGamma (b ω : ℝ) : ℝ := Real.exp (-((b * ω + 1) ^ 2) / 2)

def litAlpha (b ν μ : ℝ) : ℝ :=
  litRate * Real.exp (-(b ^ 2) * ((ν + μ) / 2) ^ 2 / 4 - b * ((ν + μ) / 2) / 2 -
    b ^ 2 * (ν - μ) ^ 2 / 8)

theorem litKappa_pos : 0 < litKappa := by unfold litKappa; positivity

theorem litRate_pos : 0 < litRate := by unfold litRate; positivity

theorem litBeta_eq : litBeta = Real.sqrt 8 := by
  unfold litBeta
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

theorem litBeta_scale (b : ℝ) : litBeta * litScale b = b := by
  rw [litBeta_eq, litScale, mul_div_cancel₀ _ (by positivity)]

theorem litScale_sq (b ν : ℝ) : (litScale b * ν) ^ 2 = b ^ 2 * ν ^ 2 / 8 := by
  rw [litScale, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  ring

theorem lit_fHat (b ν : ℝ) :
    fHat litBeta litKappa (litScale b * ν) = Real.exp (-(b ^ 2) * ν ^ 2 / 8 - b * ν / 4) := by
  rw [fHat, litScale_sq, ← mul_assoc litBeta, litBeta_scale, litKappa, div_pow,
    Real.sq_sqrt (by norm_num)]
  congr 1
  ring

theorem litAlpha_factor (b ν μ : ℝ) :
    litAlpha b ν μ = litRate * (wHat (litScale b * ν - litScale b * μ) *
      (fHat litBeta litKappa (litScale b * ν) * fHat litBeta litKappa (litScale b * μ))) := by
  rw [litAlpha, wHat, ← mul_sub, litScale_sq, lit_fHat, lit_fHat, ← Real.exp_add,
    ← Real.exp_add]
  congr 2
  ring

theorem lit_tanh_weight (b ν : ℝ) :
    (1 - Real.tanh (b * ν / 4)) / 2 = 1 / (1 + Real.exp (litBeta * (litScale b * ν) / 2)) := by
  rw [← mul_assoc litBeta, litBeta_scale, Real.tanh_eq,
    show b * ν / 2 = b * ν / 4 + b * ν / 4 by ring, Real.exp_add, Real.exp_neg]
  have h := Real.exp_pos (b * ν / 4)
  field_simp
  ring

end StationaryStates.Common
