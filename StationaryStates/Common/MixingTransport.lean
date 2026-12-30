import StationaryStates.Common.ScaleStatement
import StationaryStates.Common.MixingWindow
import StationaryStates.Common.MixingFinite

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} {T : FiniteSystem d q} (P : BoxPredual d q) (γ : BoxEquilibrium d q)
variable [NeZero q] {W : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {M : ℝ} {e : ℕ → ℝ} (hs : QuasiFlowScales T W M e)
    (hd : BoxTraceDual T P) (hg : ∀ Y D x, GKForm (T Y D x)) (hq : 1 ≤ q)

theorem QuasiDynamics.persist (h : QuasiDynamics T W)
    (A : QuasiLocal d q) (z : ℂ) {s t : ℝ} (hs₀ : 0 ≤ s) (ht : s ≤ t) :
    ‖W t A - z • 1‖ ≤ ‖W s A - z • 1‖ := by
  obtain ⟨h1,_,hc⟩ := h.2.2.2.2.2.1 (t-s) (sub_nonneg.mpr ht)
  have H := ContinuousLinearMap.le_of_opNorm_le _ hc (W s A - z • 1)
  rw [map_sub,map_smul,h1,one_mul,← ContinuousLinearMap.comp_apply,
    ← h.2.2.2.1 (t-s) s (sub_nonneg.mpr ht) hs₀,sub_add_cancel] at H
  exact H

include hs hd hg hq in
theorem mixingTransport (r : ℕ) :
    ∀ᶠ N in atTop, ∃ h : r ≤ N, ∀ t ∈ Set.Icc 0 (cutWindow d M N), ∀ ε : ℝ, 0 ≤ ε →
      boxMixesAt P γ N t ε → ∀ A : LocalObs (latticeBox d r) q,
      ‖W t ((quasiInclusion d q) r A) - boxMean γ h A • 1‖ ≤ (cutTheta d M e N + 2 * ε) * ‖A‖ := by
  filter_upwards [hs.2.2.2.2.2 r] with N hN
  obtain ⟨h,hb⟩ := hN
  refine ⟨h,fun t ht ε hε hm A => ?_⟩
  have hu := boxMixesAt_local P γ hd hg hq h ht.1 hε hm A
  rw [← quasiInclusion_norm N,map_sub,map_smul,map_one] at hu
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hb A t ht) hu)

def MixingApproximation (W : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q)
    (γ : BoxEquilibrium d q) : Prop :=
  ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∃ h : r ≤ N, ∀ A : LocalObs (latticeBox d r) q,
    ∀ᶠ t : ℝ in atTop, ‖W t ((quasiInclusion d q) r A) - boxMean γ h A • 1‖ ≤ ε * ‖A‖

include hs hd hg hq in
theorem BoxMixing.approximation (hM : 2 ≤ M) (hm : BoxMixing P γ) :
    MixingApproximation W γ := by
  intro r ε hε
  have hδ : 0 < ε/3 := by positivity
  have hθ := hs.2.2.2.2.1 0
  simp only [Real.rpow_zero,one_mul] at hθ
  filter_upwards [mixingTransport P γ hs hd hg hq r,
    hm.window P γ M hM _ hδ,hθ.eventually (gt_mem_nhds hδ)] with N hn hN he
  obtain ⟨h,H⟩ := hn
  obtain ⟨s,hs₀,hs',hms⟩ := hN
  refine ⟨h,fun A => (eventually_ge_atTop s).mono fun t ht => ?_⟩
  refine (hs.1.persist _ _ hs₀ ht).trans ((H s ⟨hs₀,hs'.le⟩ _ hδ.le hms A).trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (norm_nonneg A)

end StationaryStates.Common
