import StationaryStates.Common.MixingTimes
import StationaryStates.Common.ScaleDecay

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open scoped ENNReal
variable {d q : ℕ} {T : FiniteSystem d q} (P : BoxPredual d q) (γ : BoxEquilibrium d q)

theorem rateLog_tendsto (d : ℕ) (C b α : ℝ) (hb : 0 < b) (ha : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun N : ℕ =>
      C * ((latticeBox d N).card : ℝ) ^ b * Real.exp (-α*(Real.log (N : ℝ)/δ))) atTop (𝓝 0) := by
  let δ := (α/2) / ((d : ℝ)*b+1)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  have hs : δ * ((d : ℝ)*b) ≤ α - α/2 := by
    have he : δ * ((d : ℝ)*b+1) = α/2 := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hδ]
  have ht : Tendsto (fun N : ℕ => Real.log (N : ℝ)/δ) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hδ
  have hlim := (Real.tendsto_exp_atBot.comp
    (ht.const_mul_atTop_of_neg (show -(α/2) < 0 by linarith))).const_mul (5^((d : ℝ)*b) : ℝ)
  rw [mul_zero] at hlim
  simp only [mul_assoc]
  conv_rhs => rw [← mul_zero C]
  apply Filter.Tendsto.const_mul
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hn
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have he : cutScaleChoice δ (Real.log (N : ℝ)/δ) = N := by
    rw [cutScaleChoice,mul_div_cancel₀ _ hδ.ne',Real.exp_log (by linarith),Nat.ceil_natCast]
  have hu := cutScaleChoice_decay d hb hδ hs (div_nonneg (Real.log_nonneg hN) hδ.le)
  rwa [he] at hu

theorem BoxMixingRate.mixing {C b α : ℝ} (hr : BoxMixingRate P γ C b α) (hb : 0 < b)
    (ha : 0 < α) : BoxMixing P γ := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := rateLog_tendsto d C b α hb ha
  have hs : Tendsto (fun N : ℕ => (Real.log (N : ℝ))^(2*d+2+1) / (N:ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2*d+2+1)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hl := ENNReal.tendsto_ofReal (hs.div_const δ)
  rw [zero_div, ENNReal.ofReal_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [h.eventually (gt_mem_nhds hε),eventually_ge_atTop 1] with N he hn
  have ht : 0 ≤ Real.log (N : ℝ) / δ :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hδ.le
  have hm : boxMixesAt P γ N (Real.log (N : ℝ)/δ) ε :=
    fun ρ => (hr N hn _ ht ρ).trans he.le
  refine (mul_le_mul_of_nonneg_right (boxMixTime_le P γ ht hm) (zero_le _)).trans ?_
  rw [← ENNReal.ofReal_mul ht,pow_succ]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

end StationaryStates.Common
