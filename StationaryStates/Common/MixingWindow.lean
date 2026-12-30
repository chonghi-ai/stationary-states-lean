import StationaryStates.Common.MixingTimes

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open scoped ENNReal
variable {d q : ℕ} {T : FiniteSystem d q} (P : BoxPredual d q) (γ : BoxEquilibrium d q)

theorem mixingWindow_product (d : ℕ) (M : ℝ) (hM : 2 ≤ M) {N : ℕ} (hn : 2 ≤ N) :
    ENNReal.ofReal (cutWindow d M N) *
    ENNReal.ofReal ((Real.log (N : ℝ))^(2*d+2) / N) = ENNReal.ofReal (cutConstant d M)⁻¹ := by
  have hn' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp := Real.log_pos hn'
  have hn0 : (0 : ℝ) < N := by linarith
  have hm : 0 < M := by linarith
  have hc : 0 < cutConstant d M := by unfold cutConstant; positivity
  unfold cutWindow
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

theorem BoxMixing.window (h : BoxMixing P γ) (M : ℝ) (hM : 2 ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∃ t : ℝ, 0 ≤ t ∧ t < cutWindow d M N ∧ boxMixesAt P γ N t ε := by
  have hm : 0 < M := by linarith
  have hc : 0 < cutConstant d M := by unfold cutConstant; positivity
  have hp := ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)
  filter_upwards [(h ε hε).eventually (gt_mem_nhds hp),eventually_ge_atTop 2] with N hn hn'
  apply boxMixTime_lt
  exact lt_of_not_ge fun hu => (not_lt_of_ge
    ((mixingWindow_product d M hM hn').ge.trans
      (mul_le_mul_of_nonneg_right hu (zero_le _)))) hn

end StationaryStates.Common
