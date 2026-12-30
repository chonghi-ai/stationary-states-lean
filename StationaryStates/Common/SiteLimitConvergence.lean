import StationaryStates.Common.SiteLimitInterior

/-! Generator convergence on every fixed local input, using the exact bulk truncation. -/

noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator Topology
open Filter

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n : ℕ, Set.range (ι n)))
    (T : FiniteSystem d q) (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M)
    {D D' : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ D)
    {e : ℕ → ℝ} (hl : SystemLocality T e)
    (he : Tendsto e atTop (𝓝 0))
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (he0 : ∀ j, 0 ≤ e j)
    (hsumm : Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0))
    (hd : 1 ≤ d)

variable (K c : ℝ) (hK : 0 < K) (hct : 0 < c)
    (hdecay : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c*j))

include he0 hd hK hct hdecay in
theorem siteInterior_scalar_decay :
    Tendsto (fun n => ((bulkInterior d n).card : ℝ) * e (logCutoff n)) atTop (𝓝 0) := by
  have hh := (log_weight_decay d hd K c hK hct e he0 hdecay 0 d).1.const_mul (2^d)
  simp only [Real.rpow_zero, one_mul, mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity) (he0 _)) ?_ hh
  filter_upwards [bulk_cards_bound d] with n h
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.1 (he0 _)

include hiso hcomp hdense hc hb hl he0 hd hK hct hdecay

theorem siteInterior_sum_decay :
    Tendsto (fun n => (∑ x ∈ bulkInterior d n, siteLimit ι T x) - ambientGenerator ι T n)
      atTop (𝓝 0) := by
  have he' := siteWeight_tendsto d e he0 (decay_moment d K c hK hct e he0 hdecay)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (siteInterior_scalar_decay he0 hd K c hK hct hdecay)
  filter_upwards [logCutoff_bounds] with n hn
  exact siteInterior_sum_bound ι hiso hcomp hdense T hc hb hl he' n hn.1 hn.2.1

include hs h1 in
theorem ambientGenerator_tendsto (r : ℕ) (A : LocalObs (latticeBox d r) q) :
    Tendsto (fun H => ambientGenerator ι T H (ι r A)) atTop (𝓝 (latticeGenerator ι T (ι r A))) := by
  have hm := decay_moment d K c hK hct e he0 hdecay
  have h₁ := siteInterior_sum_tendsto ι hiso hcomp hdense T hc hb hl
    (siteWeight_tendsto d e he0 hm) hs h1 he0 hm hd r A
  have ha : Continuous (fun G : E →L[ℂ] E => G (ι r A)) := continuous_id.clm_apply continuous_const
  have h₂ := (ha.tendsto _).comp
    (siteInterior_sum_decay ι hiso hcomp hdense T hc hb hl he0 hd K c hK hct hdecay)
  have h := h₁.sub h₂
  simp only [Function.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
    sub_zero, sub_sub_cancel] at h
  exact h

end StationaryStates.Common
