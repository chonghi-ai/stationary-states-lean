import StationaryStates.Batch52

/-! B v4 L634–636, the distance from a real scalar multiple of the unit.
The minimum is attained, including for the zero algebra. -/
noncomputable section
namespace StationaryStates.Common

variable {E : Type} [CStarAlgebra E]

def realOscillation (A : E) : ℝ := ⨅ c : ℝ, ‖A - c • (1 : E)‖

theorem realOscillation_min (A : E) :
    ∃ c : ℝ, ‖A - c • (1 : E)‖ = realOscillation A ∧
      ∀ t : ℝ, realOscillation A ≤ ‖A - t • (1 : E)‖ := by
  let f : ℝ → ℝ := fun t => ‖A - t • (1 : E)‖
  have hm : ∃ c, ∀ t, f c ≤ f t := by
    rcases subsingleton_or_nontrivial E with he | he
    · exact ⟨0, fun t => le_of_eq (congrArg norm (Subsingleton.elim _ _))⟩
    let S := Set.Icc (-(2 * ‖A‖)) (2 * ‖A‖)
    have h0 : (0 : ℝ) ∈ S := Set.mem_Icc.mpr ⟨by simp, by positivity⟩
    have hf : Continuous f := (continuous_const.sub (continuous_id.smul continuous_const)).norm
    obtain ⟨c,_,hc⟩ := isCompact_Icc.exists_isMinOn ⟨0,h0⟩ hf.continuousOn
    refine ⟨c, fun t => ?_⟩
    by_cases ht : |t| ≤ 2 * ‖A‖
    · exact hc (Set.mem_Icc.mpr (abs_le.mp ht))
    have h := norm_sub_norm_le (t • (1 : E)) A
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs, norm_sub_rev] at h
    refine (hc h0).trans ?_
    change ‖A - (0 : ℝ) • (1 : E)‖ ≤ ‖A - t • (1 : E)‖
    rw [zero_smul, sub_zero]
    linarith only [h, ht]
  obtain ⟨c,hc⟩ := hm
  have he : realOscillation A = f c :=
    ciInf_eq_of_forall_ge_of_forall_gt_exists_lt hc (fun _ hw => ⟨c,hw⟩)
  exact ⟨c, he.symm, fun t => he.trans_le (hc t)⟩

theorem realOscillation_nonneg (A : E) : 0 ≤ realOscillation A := by
  obtain ⟨c,hc,_⟩ := realOscillation_min A
  rw [← hc]
  exact norm_nonneg _

theorem realOscillation_le (A : E) : realOscillation A ≤ ‖A‖ := by
  obtain ⟨_,_,hle⟩ := realOscillation_min A
  simpa only [zero_smul, sub_zero] using hle 0

theorem realOscillation_bound (P : E →L[ℂ] E) (h1 : P 1 = 0) (A : E) :
    ‖P A‖ ≤ ‖P‖ * realOscillation A := by
  obtain ⟨c,hc,_⟩ := realOscillation_min A
  have h := P.le_opNorm (A - c • (1 : E))
  rwa [map_sub, P.map_smul_of_tower, h1, smul_zero, sub_zero, hc] at h

end StationaryStates.Common
