import StationaryStates.Common.MixingTransport
import StationaryStates.Common.OrbitCompact

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q}
    {γ : BoxEquilibrium d q} {W : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ}

theorem quasi_unit_norm (d q : ℕ) [NeZero q] : ‖(1 : QuasiLocal d q)‖ = 1 := by
  have h := quasiInclusion_norm (d := d) (q := q) 0 1
  rw [map_one] at h
  exact h.trans norm_one

theorem quasi_unit_functional (d q : ℕ) [NeZero q] :
    ∃ ν : QuasiLocal d q →L[ℂ] ℂ, ‖ν‖ ≤ 1 ∧ ν 1 = 1 := by
  obtain ⟨ν,hν,he⟩ := exists_dual_vector'' ℂ (1 : QuasiLocal d q)
  rw [quasi_unit_norm,RCLike.ofReal_one] at he
  exact ⟨ν,hν,he⟩

theorem QuasiCluster.scalar_bound (h : QuasiCluster W ν ω) (hν : ‖ν‖ ≤ 1) (h1 : ν 1 = 1)
    (A : QuasiLocal d q) (z : ℂ) (b : ℝ)
    (hc : ∀ᶠ t : ℝ in atTop, ‖W t A - z • 1‖ ≤ b) : ‖ω A - z‖ ≤ b := by
  refine (isClosed_le (((quasiWeak_eval A).sub continuous_const).norm)
    continuous_const).mem_of_mapClusterPt (show MapClusterPt _ _ _ from h) ?_
  filter_upwards [hc] with t ht
  have hu := ContinuousLinearMap.le_of_opNorm_le _ hν (W t A - z • 1)
  rw [one_mul,map_sub,map_smul,h1,smul_eq_mul,mul_one] at hu
  exact hu.trans ht

theorem QuasiCluster.mixing_local (h : QuasiCluster W ν ω) (hν : ‖ν‖ ≤ 1) (h1 : ν 1 = 1)
    (ha : MixingApproximation W γ) (r : ℕ) (A : LocalObs (latticeBox d r) q) :
    Tendsto (fun t : ℝ => W t ((quasiInclusion d q) r A)) atTop (𝓝 (ω ((quasiInclusion d q) r A) • 1)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (2 * (‖A‖+1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := (ha r δ hδ).exists
  obtain ⟨hn,hb⟩ := hN
  have hu := h.scalar_bound hν h1 _ _ _ (hb A)
  filter_upwards [hb A] with t ht
  rw [dist_eq_norm]
  have hx : ‖boxMean γ hn A • (1 : QuasiLocal d q) - ω ((quasiInclusion d q) r A) • 1‖ ≤ δ * ‖A‖ := by
    rw [← sub_smul,norm_smul,quasi_unit_norm,mul_one,norm_sub_rev]
    exact hu
  refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht hx)).trans_lt ?_
  have he : δ * (2 * (‖A‖+1)) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith only [he,hδ]

def BoxGibbsConvergence (γ : BoxEquilibrium d q)
    (ω : QuasiLocal d q →L[ℂ] ℂ) : Prop :=
  ∀ r : ℕ, ∀ A : LocalObs (latticeBox d r) q, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N in atTop, ∃ h : r ≤ N, ‖ω ((quasiInclusion d q) r A) - boxMean γ h A‖ < ε

theorem QuasiCluster.mixing_gibbs (h : QuasiCluster W ν ω) (hν : ‖ν‖ ≤ 1) (h1 : ν 1 = 1)
    (ha : MixingApproximation W γ) : BoxGibbsConvergence γ ω := by
  intro r A ε hε
  let δ := ε / (‖A‖+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [ha r δ hδ] with N hn
  obtain ⟨hr,hb⟩ := hn
  refine ⟨hr,(h.scalar_bound hν h1 _ _ _ (hb A)).trans_lt ?_⟩
  have he : δ * (‖A‖+1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith only [he,hδ]

end StationaryStates.Common
