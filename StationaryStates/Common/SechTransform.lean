import StationaryStates.Common.SechBeta

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real Set

def sechContour (ν : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * z * ν) / Complex.cosh z

theorem sechBeta_point (ν x : ℝ) :
    (2*exp (2*x)/(1+exp (2*x))^2) •
    ((sechChange x : ℂ) ^ (sechArg ν - 1) *
      (1 - (sechChange x : ℂ)) ^ (1-sechArg ν-1)) = sechContour ν x := by
  have a := (sechChange_mem x).1
  have b := sub_pos.mpr (sechChange_mem x).2
  have h : 0 < 1 + exp (2*x) := by positivity
  rw [show (1:ℂ) - sechChange x = ((1-sechChange x:ℝ):ℂ) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr a.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr b.ne'),
    ← Complex.ofReal_log a.le, ← Complex.ofReal_log b.le, (sechChange_log x).1,
    (sechChange_log x).2,← Complex.exp_add]
  have hh : ((2*x-log (1+exp (2*x)):ℝ):ℂ) * (sechArg ν-1) +
      ((-log (1+exp (2*x)):ℝ):ℂ) * (1-sechArg ν-1) =
      ((log (1+exp (2*x))-x:ℝ):ℂ) + Complex.I * x * ν := by
    unfold sechArg
    push_cast
    ring
  rw [hh,Complex.exp_add,← Complex.ofReal_exp,exp_sub,exp_log h,Complex.real_smul,
    sechContour,← Complex.ofReal_cosh,← mul_assoc,← Complex.ofReal_mul,div_eq_inv_mul (Complex.exp _),
    ← Complex.ofReal_inv]
  congr 2
  rw [cosh_eq,exp_neg,two_mul x,exp_add]
  field_simp
  ring

theorem sechContour_real (ν : ℝ) :
    (∫ x : ℝ, sechContour ν x) = (π:ℂ) / (cosh (π*ν/2) : ℝ) := by
  rw [← sechBeta_eval,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← sechChange_image,
    integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
      (fun x _ => (sechChange_deriv x).hasDerivWithinAt) (sechChange_mono.monotoneOn _),
    setIntegral_univ]
  simp_rw [sechBeta_point]

end StationaryStates.Common
