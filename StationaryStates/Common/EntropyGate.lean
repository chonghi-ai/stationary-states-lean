import StationaryStates.Batch52

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
def entropyGate (A B s : ℝ) : ℝ := 2/(A+B*(1/2+s))

variable {A B : ℝ}

theorem entropyGate_integrable (ha : 0 < A) (hb : 0 < B) :
    IntervalIntegrable (entropyGate A B) volume (-(1/2)) (1/2) := by
  apply ContinuousOn.intervalIntegrable
  refine continuousOn_const.div (by fun_prop) ?_
  intro x hx
  rw [Set.uIcc_of_le (by norm_num)] at hx
  have h : 0 ≤ 1/2+x := by linarith [hx.1]
  exact (add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le h)).ne'

theorem entropyGate_integral (ha : 0 < A) (hb : 0 < B) :
    (∫ s in (-(1/2):ℝ)..1/2, entropyGate A B s) = 2/B*log ((A+B)/A) := by
  let F := fun s : ℝ => 2/B * log (A+B*(1/2+s))
  have hd (x : ℝ) (hx : x ∈ Set.uIcc (-(1/2):ℝ) (1/2)) :
      HasDerivAt F (entropyGate A B x) x := by
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hp : 0 < A+B*(1/2+x) :=
      add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le (by linarith [hx.1]))
    have h := (((hasDerivAt_id' x).const_add (1/2)).const_mul B).const_add A
    unfold F entropyGate
    convert (h.log hp.ne').const_mul (2/B) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (entropyGate_integrable ha hb)]
  unfold F
  rw [log_div (by positivity) ha.ne', show (1/2:ℝ)+1/2 = 1 by norm_num,
    add_neg_cancel,mul_zero,mul_one,add_zero,mul_sub]

end StationaryStates.Common
