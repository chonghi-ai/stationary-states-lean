import StationaryStates.Batch14

/-! Explicit first and second derivatives of the Gaussian times a logistic weight. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory

def kWeight (β x : ℝ) : ℝ := (1 + Real.exp (β * x / 2))⁻¹

def kSlope (β x : ℝ) : ℝ := -x - β / 2 * (1 - kWeight β x)

def kSymbol (β x : ℝ) : ℂ := (kHat β x : ℂ)

def kFirst (β x : ℝ) : ℂ := kSymbol β x * (kSlope β x : ℂ)

def kSecond (β x : ℝ) : ℂ :=
  kFirst β x * (kSlope β x : ℂ) +
    kSymbol β x * ((-1 - (β / 2) ^ 2 * kWeight β x * (1 - kWeight β x) : ℝ) : ℂ)

theorem kWeight_deriv (β x : ℝ) :
    HasDerivAt (kWeight β) (-(β / 2) * kWeight β x * (1 - kWeight β x)) x := by
  have h := (((hasDerivAt_id' x).const_mul β).div_const 2).exp.const_add 1
  have hp : 0 < 1 + Real.exp (β * x / 2) := by positivity
  refine (h.inv hp.ne').congr_deriv ?_
  unfold kWeight
  field_simp
  ring

theorem kSlope_deriv (β x : ℝ) :
    HasDerivAt (kSlope β) (-1 - (β / 2) ^ 2 * kWeight β x * (1 - kWeight β x)) x := by
  refine ((hasDerivAt_id' x).neg.sub
    (((kWeight_deriv β x).const_sub 1).const_mul (β / 2))).congr_deriv ?_
  ring

theorem kSymbol_hasDerivAt (β x : ℝ) : HasDerivAt (kSymbol β) (kFirst β x) x := by
  have hw : HasDerivAt wHat (wHat x * (-x)) x := by
    refine (((hasDerivAt_id' x).pow 2).neg.div_const 2).exp.congr_deriv ?_
    norm_num [wHat]
    ring
  have h : HasDerivAt (kHat β) (kHat β x * kSlope β x) x := by
    have hk : kHat β = fun t => wHat t * kWeight β t := by
      funext t
      exact div_eq_mul_inv _ _
    rw [hk]
    refine (hw.fun_mul (kWeight_deriv β x)).congr_deriv ?_
    unfold kSlope
    ring
  simpa only [Complex.ofReal_mul, kFirst, kSymbol] using h.ofReal_comp

theorem kFirst_hasDerivAt (β x : ℝ) : HasDerivAt (kFirst β) (kSecond β x) x :=
  (kSymbol_hasDerivAt β x).fun_mul (kSlope_deriv β x).ofReal_comp

end StationaryStates.Common
