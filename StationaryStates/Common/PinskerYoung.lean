import StationaryStates.Common.PinskerScalar

/-! Apply the rational bound to a real entry and then to the two
components of a complex matrix coefficient. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

theorem pinsker_entry {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b t : ℝ) :
    2*t*((x-y)*(a*b)) ≤
      2*((x*(Real.log x - Real.log y)-x+y)*(a*a)) + (t^2/3)*((x+2*y)*(b*b)) := by
  have hm : 0 < 3*(x+2*y) := by positivity
  apply le_of_mul_le_mul_left _ hm
  linarith only [mul_le_mul_of_nonneg_right (pinsker_scalar hx hy) (sq_nonneg a),
    sq_nonneg (3*(x-y)*a-t*(x+2*y)*b)]

theorem pinsker_complex {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (w z : ℂ) (t : ℝ) :
    2*t*((x-y)*(w * star z).re) ≤
      2*((x*(Real.log x - Real.log y)-x+y)*(w * star w).re) +
      (t^2/3)*((x+2*y)*(z * star z).re) := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add]
  linarith only [pinsker_entry hx hy w.re z.re t, pinsker_entry hx hy w.im z.im t]

end StationaryStates.Common
