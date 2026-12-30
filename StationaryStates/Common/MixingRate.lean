import StationaryStates.Common.MixingLimit
import StationaryStates.Common.MixingLog

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} {T : FiniteSystem d q} (P : BoxPredual d q) (γ : BoxEquilibrium d q)
variable [NeZero q] {W : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {M : ℝ} {e : ℕ → ℝ} (hs : QuasiFlowScales T W M e)
    (hd : BoxTraceDual T P) (hg : ∀ Y D x, GKForm (T Y D x)) (hq : 1 ≤ q)
variable {ω : QuasiLocal d q →L[ℂ] ℂ}

def QuasiRate (W : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q)
    (ω : QuasiLocal d q →L[ℂ] ℂ) (α : ℝ) : Prop :=
  ∀ r : ℕ, ∀ α' : ℝ, 0 < α' → α' < α → ∃ C : ℝ, 0 < C ∧
  ∀ A : LocalObs (latticeBox d r) q, ∀ t : ℝ, 0 ≤ t →
    ‖W t ((quasiInclusion d q) r A) - ω ((quasiInclusion d q) r A) • 1‖ ≤ C * Real.exp (-α'*t) * ‖A‖

theorem QuasiConverges.distance (hc : QuasiConverges W ω) (hω : QuasiState ω)
    (hp : QuasiDynamics T W) {t : ℝ} (ht : 0 ≤ t) (B : QuasiLocal d q) (z : ℂ) :
    ‖W t B - ω B • 1‖ ≤ 2 * ‖W t B - z • 1‖ := by
  have hu := hω.apply_le (W t B - z • 1)
  rw [map_sub,hc.invariant hp t ht,map_smul,hω.1,smul_eq_mul,mul_one] at hu
  have hz : ‖z • (1 : QuasiLocal d q) - ω B • 1‖ ≤ ‖W t B - z • 1‖ := by
    rw [← sub_smul,norm_smul,quasi_unit_norm,mul_one,norm_sub_rev]
    exact hu
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (le_refl _) hz)

include hs hd hg hq in
theorem BoxMixingRate.local {C b α : ℝ} (hC : 0 < C) (hb : 0 < b) (hM : 2 ≤ M)
    (hr : BoxMixingRate P γ C b α) (hω : QuasiState ω) (hc : QuasiConverges W ω) :
    QuasiRate W ω α := by
  intro r α' hα' ha
  obtain ⟨K,hK,hk⟩ := cutTheta_rate d M hM e hs.2.2.2.2.1 C b α α' hC hb hα' ha
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 (mixingTransport P γ hs hd hg hq r)
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.1 (hk (max N₀ 1))
  refine ⟨max (2*K) (2 * Real.exp (α'*t₀)),lt_max_of_lt_left (by positivity),?_⟩
  intro A t ht
  by_cases h : t₀ ≤ t
  · obtain ⟨N,hn,hw,he⟩ := ht₀ t h
    obtain ⟨g,hg'⟩ := hN N ((le_max_left _ _).trans hn)
    have hm := hr N ((le_max_right _ _).trans hn) t ht
    have hu := (hg' t ⟨ht,hw⟩ _ (by positivity) hm A).trans (mul_le_mul_of_nonneg_right he (norm_nonneg A))
    refine (hc.distance hω hs.1 ht _ _).trans ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le) (norm_nonneg A)
  · have hu := hc.distance hω hs.1 ht ((quasiInclusion d q) r A) 0
    rw [zero_smul,sub_zero] at hu
    have hb' := ContinuousLinearMap.le_of_opNorm_le _ (hs.1.2.2.2.2.2.1 t ht).2.2 ((quasiInclusion d q) r A)
    rw [one_mul,quasiInclusion_norm] at hb'
    refine hu.trans ((mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [mul_assoc,← Real.exp_add]
    exact le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr (by nlinarith))

end StationaryStates.Common
