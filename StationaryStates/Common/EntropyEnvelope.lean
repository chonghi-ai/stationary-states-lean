import StationaryStates.Common.EntropyTail

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Real
variable {β s : ℝ}
def entropyEnvelope (β t : ℝ) : ℝ :=
  (1/(4*β)) * (exp (-(2*π/β) * |t-β|) + exp (-(2*π/β) * |t+β|))

theorem entropyEnvelope_integrable (hβ : 0 < β) :
    Integrable (entropyEnvelope β) volume := by
  have h := drift_exp_integrable (2*π/β) (by positivity)
  exact ((h.comp_sub_right β).add (h.comp_add_right β)).const_mul _

theorem entropyEnvelope_mass (hβ : 0 < β) :
    (∫ t, entropyEnvelope β t) ≤ 1/4 := by
  have h := drift_exp_integrable (2*π/β) (by positivity)
  let f := fun t : ℝ => exp (-(2*π/β) * |t|)
  unfold entropyEnvelope
  rw [integral_const_mul,integral_add (h.comp_sub_right β) (h.comp_add_right β),
    integral_sub_right_eq_self f β,integral_add_right_eq_self f β]
  unfold f
  rw [drift_exp_integral _ (by positivity)]
  field_simp
  linarith [two_le_pi]

theorem entropyEnvelope_tail (hβ : 0 < β) (hs : |s| < 1/2) (t : ℝ) (ht : β ≤ |t|) :
    entropyP β s t ≤ entropyEnvelope β t := by
  refine (entropyP_tail hβ hs t ht).trans ?_
  have he : 4/β * exp (-(2*π/β) * |t|) = (4/β / exp (2*π)) *
      exp (-(2*π/β) * (|t|-β)) := by
    rw [show -(2*π/β) * (|t|-β) = -(2*π/β)*|t| + 2*π by field_simp;ring,exp_add]
    field_simp
  rw [he,entropyEnvelope]
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · field_simp
    linarith [entropyP_exp_pi]
  · rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h] at ht ⊢
      rw [abs_of_nonneg (sub_nonneg.mpr ht)]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h] at ht ⊢
      rw [abs_of_nonpos (show t+β ≤ 0 by linarith), neg_add, ← sub_eq_add_neg]
      exact le_add_of_nonneg_left (exp_pos _).le

end StationaryStates.Common
