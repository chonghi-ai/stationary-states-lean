import StationaryStates.Common.SechStrip

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
theorem entropyAngle (hs : |s| < 1/2) : |π*s| < π/2 := by
  rw [abs_mul,abs_of_pos pi_pos]
  simpa only [mul_one_div] using mul_lt_mul_of_pos_left hs pi_pos

theorem entropyP_denom (x y : ℝ) :
    cosh (2*x) + cos (2*y) = 2*(sinh x ^ 2 + cos y ^ 2) := by
  rw [cosh_two_mul,cos_two_mul]
  linarith [cosh_sq_sub_sinh_sq x]

theorem entropyP_form (β s t : ℝ) :
    entropyP β s t =
      cos (π*s) * cosh (2*π*t/β) / (β*(sinh (2*π*t/β)^2 + cos (π*s)^2)) := by
  rw [entropyP,show 4*π*t/β = 2*(2*π*t/β) by ring, mul_assoc 2 π s,entropyP_denom]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem entropyP_pos (hβ : 0 < β) (hs : |s| < 1/2) (t : ℝ) :
    0 < entropyP β s t := by
  rw [entropyP_form]
  have hc := sechStrip_cos (entropyAngle hs)
  have hx := cosh_pos (2*π*t/β)
  positivity

theorem entropyP_continuous (hβ : 0 < β) (hs : |s| < 1/2) :
    Continuous (entropyP β s) := by
  have hc := sechStrip_cos (entropyAngle hs)
  simp_rw [show entropyP β s = fun t =>
      cos (π*s) * cosh (2*π*t/β) / (β*(sinh (2*π*t/β)^2 + cos (π*s)^2)) from
    funext (entropyP_form β s)]
  simp only [cosh_eq,sinh_eq]
  exact Continuous.div (by fun_prop) (by fun_prop) (by intro; positivity)

end StationaryStates.Common
