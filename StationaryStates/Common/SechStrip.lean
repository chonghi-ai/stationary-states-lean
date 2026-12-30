import StationaryStates.Common.EntropyKernels

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real Set

open Complex hiding exp log cos sin cosh sinh
variable {c y : ℝ}

theorem sechStrip_cos (hc : |c| < π/2) : 0 < cos c :=
  cos_pos_of_mem_Ioo (abs_lt.mp hc)

theorem sechStrip_re (x y : ℝ) :
    Complex.cosh (x+y*I) = ((cosh x * cos y:ℝ):ℂ) + (sinh x*sin y:ℝ)*I := by
  simp only [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,ofReal_mul,
    ofReal_cosh,ofReal_sinh,ofReal_cos,ofReal_sin]
  ring

theorem sechStrip_denom (hc : |c| < π/2) (x : ℝ) (hy : |y| ≤ |c|) :
    exp |x| / 2 * cos c ≤ ‖Complex.cosh (x+y*I)‖ := by
  have hcos : cos c ≤ cos y := by
    rw [← cos_abs c,← cos_abs y]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hy
  have h : exp |x|/2 ≤ cosh x := by
    rw [← cosh_abs x,cosh_eq]
    linarith [exp_pos (-|x|)]
  refine (mul_le_mul h hcos (sechStrip_cos hc).le (cosh_pos _).le).trans ?_
  rw [sechStrip_re]
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simpa using le_abs_self (cosh x*cos y)

theorem sechStrip_ne (z : ℂ) (hz : |z.im| < π/2) : Complex.cosh z ≠ 0 := by
  have h := sechStrip_denom hz z.re le_rfl
  rw [Complex.re_add_im] at h
  have := sechStrip_cos hz
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h)

end StationaryStates.Common
