import StationaryStates.Common.MixingCluster

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open scoped ComplexOrder MatrixOrder
variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q}
    {γ : BoxEquilibrium d q} {W : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ}

def embeddedBoxMean (γ : BoxEquilibrium d q) {r : ℕ} (A : LocalObs (latticeBox d r) q)
    (N : ℕ) : ℂ := if h : r ≤ N then boxMean γ h A else 0

theorem BoxGibbsConvergence.tendsto (h : BoxGibbsConvergence γ ω)
    {r : ℕ} (A : LocalObs (latticeBox d r) q) :
    Tendsto (embeddedBoxMean γ A) atTop (𝓝 (ω ((quasiInclusion d q) r A))) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  filter_upwards [h r A ε hε] with N hn
  obtain ⟨hr,hb⟩ := hn
  rw [embeddedBoxMean,dif_pos hr,dist_comm,dist_eq_norm]
  exact hb

theorem BoxGibbsConvergence.state (h : BoxGibbsConvergence γ ω) : QuasiState ω := by
  constructor
  · have he := h.tendsto (r := 0) 1
    rw [map_one] at he
    apply tendsto_nhds_unique he
    apply tendsto_const_nhds.congr'
    filter_upwards with N
    rw [embeddedBoxMean,dif_pos (Nat.zero_le N),boxMean,map_one,Matrix.mul_one,(γ N).normalized]
  · intro B
    have hc : IsClosed {C | 0 ≤ ω (star C * C)} :=
      isClosed_le continuous_const (ω.continuous.comp (continuous_id.star.mul continuous_id))
    refine hc.closure_subset_iff.mpr ?_ ((quasiInclusion_dense d q) B)
    rintro _ ⟨_,⟨n,rfl⟩,A,rfl⟩
    change 0 ≤ ω (star ((quasiInclusion d q) n A) * (quasiInclusion d q) n A)
    rw [← map_star,← map_mul]
    apply ge_of_tendsto (h.tendsto (star A * A))
    filter_upwards [eventually_ge_atTop n] with N hn
    rw [embeddedBoxMean,dif_pos hn,boxMean,map_mul,map_star]
    exact posSemidef_trace_product (γ N).positive (Matrix.posSemidef_conjTranspose_mul_self _)

theorem BoxGibbsConvergence.region (h : BoxGibbsConvergence γ ω)
    (X : Finset (Fin d → ℤ)) (A : LocalObs X q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∃ g : X ⊆ latticeBox d N,
      ‖ω (regionToAmbient (quasiInclusion d q) X A) - ((γ N).mat * regionEmbed g q A).trace‖ < ε := by
  obtain ⟨r,hr⟩ := ambient_cover X
  rw [regionToAmbient_eq (quasiInclusion d q) quasiInclusion_comp hr]
  filter_upwards [h r (regionEmbed hr q A) ε hε] with N hn
  obtain ⟨hN,hb⟩ := hn
  rw [boxMean,regionEmbed_trans] at hb
  exact ⟨_,hb⟩

end StationaryStates.Common
