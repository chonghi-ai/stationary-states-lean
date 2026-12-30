import StationaryStates.Common.SechShift

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real Set
open Complex hiding exp log cos sin cosh sinh
variable {c y : ℝ}

theorem sechPair (x : ℝ) (hc : |c| < π/2) :
    (Complex.cosh (x+c*I))⁻¹ + (Complex.cosh (x+(-c)*I))⁻¹ =
      4 * ((cos c * cosh x : ℝ):ℂ) / ((cosh (2*x) + cos (2*c):ℝ):ℂ) := by
  let z : ℂ := x + c*I
  let w : ℂ := x + (-c)*I
  have hz := sechStrip_ne z (by simpa [z] using hc)
  have hw := sechStrip_ne w (by simpa [w] using hc)
  have hs : Complex.cosh z + Complex.cosh w = 2 * ((cos c * cosh x : ℝ):ℂ) := by
    unfold z w
    rw [neg_mul, ← sub_eq_add_neg, Complex.cosh_add,Complex.cosh_sub, Complex.cosh_mul_I]
    push_cast
    ring
  have hp : ((cosh (2*x) + cos (2*c):ℝ):ℂ) = 2 * Complex.cosh z * Complex.cosh w := by
    have he : Complex.cosh (z+w)+Complex.cosh (z-w) = 2 * Complex.cosh z * Complex.cosh w := by
      rw [Complex.cosh_add,Complex.cosh_sub]
      ring
    rw [show z+w = ((2*x:ℝ):ℂ) by unfold z w; push_cast; ring,
      show z-w = ((2*c:ℝ):ℂ)*I by unfold z w; push_cast; ring,
      Complex.cosh_mul_I] at he
    simpa only [ofReal_add,ofReal_cosh,ofReal_cos] using he
  change (Complex.cosh z)⁻¹ + (Complex.cosh w)⁻¹ = _
  rw [hp,show 4 * ((cos c * cosh x : ℝ):ℂ) = 2 * (Complex.cosh z + Complex.cosh w) by rw [hs]; ring]
  field_simp
  ring

theorem sechModulate (x ν c : ℝ) :
    (exp (c*ν):ℂ) * sechContour ν (x+c*I) =
      (Complex.cosh (x+c*I))⁻¹ * Complex.exp (I*x*ν) := by
  rw [sechContour,← mul_div_assoc,ofReal_exp,← Complex.exp_add,ofReal_mul,
    show (c:ℂ)*ν+I*(x+c*I)*ν= I*x*ν by linear_combination (c:ℂ)*ν * Complex.I_sq,
    div_eq_inv_mul]

end StationaryStates.Common
