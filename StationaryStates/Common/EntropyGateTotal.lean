import StationaryStates.Common.EntropyGate

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
variable {A B : ℝ}
theorem entropyGate_sum (ha : 0 < A) (hb : 0 < B) :
    IntegrableOn (fun s => entropyGate A B s + entropyGate A B (-s))
      (Set.Ioo (-(1/2):ℝ) (1/2)) volume ∧
    (∫ s in Set.Ioo (-(1/2):ℝ) (1/2), entropyGate A B s + entropyGate A B (-s)) =
      4/B*log ((A+B)/A) := by
  have hu : (-(1/2):ℝ) ≤ 1/2 := by norm_num
  have hn : IntervalIntegrable (fun s => entropyGate A B (-s)) volume (-(1/2)) (1/2) := by
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.div (by fun_prop) ?_
    intro x hx
    rw [Set.uIcc_of_le hu] at hx
    have h : 0 ≤ 1/2+ -x := by linarith [hx.2]
    exact (add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le h)).ne'
  have hp := entropyGate_integrable ha hb
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hu).mp (hp.add hn),?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_add hp hn, intervalIntegral.integral_comp_neg,
    neg_neg,entropyGate_integral ha hb]
  ring

theorem entropyGate_le (ha : 0 < A) (hb : 0 < B) (hs : |s| < 1/2)
    {Q : ℝ} (hq : A ≤ Q) (hc : B*(1/2-|s|) ≤ Q) :
    1 / Q ≤ entropyGate A B s + entropyGate A B (-s) := by
  have hq0 := ha.trans_le hq
  have hn (x : ℝ) (h : |x| < 1/2) : 0 < A+B*(1/2+x) :=
    add_pos ha (mul_pos hb (by linarith [(abs_lt.mp h).1]))
  have hg (x : ℝ) (h : |x| < 1/2) : 0 ≤ entropyGate A B x :=
    div_nonneg (by norm_num) (hn x h).le
  have hm : |-s| < 1/2 := by rwa [abs_neg]
  rcases le_total 0 s with h|h
  · refine le_add_of_nonneg_of_le (hg _ hs) ?_
    rw [abs_of_nonneg h] at hc
    rw [entropyGate,div_le_div_iff₀ hq0 (hn _ hm)]
    linarith
  · refine le_add_of_le_of_nonneg ?_ (hg _ hm)
    rw [abs_of_nonpos h] at hc
    rw [entropyGate,div_le_div_iff₀ hq0 (hn _ hs)]
    linarith

end StationaryStates.Common
