import StationaryStates.Common.EntropyLower
import StationaryStates.Common.EntropyPTilt

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
def driftTailConstant (β : ℝ) : ℝ := tiltedMass gaussianKernel (-(2*π/β)) / β

theorem driftTailConstant_pos (hβ : 0 < β) : 0 < driftTailConstant β := by
  refine div_pos (integral_pos_of_integrable_nonneg_nonzero (x := 0) ?_
    (gaussianKernel_hasTilt _) ?_ ?_) hβ
  · unfold gaussianKernel
    fun_prop
  · exact fun t => mul_nonneg (norm_nonneg _) (exp_pos _).le
  · rw [gaussianKernel,Complex.norm_of_nonneg (by positivity)]
    positivity

theorem entropyQ_lower_exp (hβ : 0 < β) (hs : |s| < 1/2) (u : ℝ) :
    driftTailConstant β * exp (-(2*π/β)* |u|) * (1/2-|s|) ≤ entropyQ β s u := by
  let r := 2*π/β
  have hr : 0 < r := by unfold r; positivity
  let f := fun t => ‖gaussianKernel t‖ * exp (-r * |t|)
  have hi : Integrable f volume := gaussianKernel_hasTilt _
  let c := (1/2-|s|) / β * exp (-r* |u|)
  have e : driftTailConstant β * exp (-r* |u|) * (1/2-|s|) =
      ∫ t, c * f (u-t) := by
    rw [integral_const_mul,integral_sub_left_eq_self]
    change (∫ t, f t) / β * exp (-r* |u|) * (1/2-|s|) = _
    unfold c
    ring
  rw [e,entropyQ]
  refine integral_mono ((hi.comp_sub_left u).const_mul c) (entropyQ_integrand hβ hs u) ?_
  intro t
  apply le_trans _ (mul_le_mul_of_nonneg_left (entropyP_lower hβ hs t)
    (gaussianKernel_re_pos _).le)
  have hn : ‖gaussianKernel (u-t)‖ = (gaussianKernel (u-t)).re := by
    rw [gaussianKernel,Complex.ofReal_re,Complex.norm_of_nonneg (by positivity)]
  dsimp only [c,f]
  rw [hn, mul_mul_mul_comm,← exp_add,mul_comm ((1/2-|s|)/β),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (gaussianKernel_re_pos _).le
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sub_nonneg.mpr hs.le) hβ.le)
  rw [exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hr.le)
  simpa only [sub_sub_cancel] using (abs_sub u (u-t))

end StationaryStates.Common
