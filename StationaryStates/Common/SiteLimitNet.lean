import StationaryStates.Common.SiteLimitLocality

/-! The single-site generator as the norm limit along all finite regions ordered by inclusion. -/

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

def siteLimit (x : Fin d → ℤ) : E →L[ℂ] E :=
  limUnder atTop (fun D => quasiSite ι T D x)

def latticeGenerator (A : E) : E :=
  ∑' x, siteLimit ι T x A

include hiso hcomp hdense hc hb hl he in
theorem quasiSite_cauchy (x : Fin d → ℤ) :
    CauchySeq (fun D => quasiSite ι T D x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hvan : Tendsto (fun m => e m + e m) atTop (𝓝 0) := by
    simpa only [zero_add] using he.add he
  obtain ⟨m,hm,hεm⟩ := ((eventually_ge_atTop 1).and (hvan.eventually (gt_mem_nhds hε))).exists
  exact ⟨latticeBall m x, fun _ hD _ hD' =>
    (quasiSite_pair ι hiso hcomp hdense T hc hb hl x hm hD hD').trans_lt hεm⟩

include hiso hcomp hdense hc hb hl he in
theorem siteLimit_tendsto (x : Fin d → ℤ) :
    Tendsto (fun D => quasiSite ι T D x) atTop (𝓝 (siteLimit ι T x)) :=
  (quasiSite_cauchy ι hiso hcomp hdense T hc hb hl he x).tendsto_limUnder

include hiso hcomp hdense hc hb hl he in
theorem siteLimit_bound (x : Fin d → ℤ) :
    ‖siteLimit ι T x‖ ≤ M := by
  apply le_of_tendsto (siteLimit_tendsto ι hiso hcomp hdense T hc hb hl he x).norm
  filter_upwards [eventually_ge_atTop ({x} : Finset (Fin d → ℤ))] with D hD
  exact quasiSite_bound ι hiso hcomp hdense T hc hb
    (show x ∈ D from hD (Finset.mem_singleton_self x))

include hiso hcomp hdense hc hb hl he in
theorem siteLimit_apply_tendsto (x : Fin d → ℤ) (A : E) :
    Tendsto (fun D => quasiSite ι T D x A) atTop (𝓝 (siteLimit ι T x A)) := by
  have ha : Continuous (fun G : E →L[ℂ] E => G A) := continuous_id.clm_apply continuous_const
  exact (ha.tendsto _).comp (siteLimit_tendsto ι hiso hcomp hdense T hc hb hl he x)

include hiso hcomp hdense hc hb hl he in
theorem siteLimit_one (h1 : SystemKillsOne T) (x : Fin d → ℤ) :
    siteLimit ι T x 1 = 0 := by
  have h := siteLimit_apply_tendsto ι hiso hcomp hdense T hc hb hl he x 1
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({x} : Finset (Fin d → ℤ))] with D hD
  exact (quasiSite_one ι hiso hcomp hdense T hc hb
    (show x ∈ D from hD (Finset.mem_singleton_self x)) h1).symm

include hiso hcomp hdense hc hb hl he hx in
theorem siteLimit_locality {i : ℕ} (hi : 1 ≤ i)
    (hz : ∀ z ∉ D, (i : ℝ) ≤ dist z x) :
    ‖siteLimit ι T x - quasiSite ι T D x‖ ≤ e i := by
  have h := siteLimit_tendsto ι hiso hcomp hdense T hc hb hl he x
  apply le_of_tendsto (h.sub (tendsto_const_nhds (x := quasiSite ι T D x))).norm
  filter_upwards [eventually_ge_atTop D] with D' hD
  exact quasiSite_locality ι hiso hcomp hdense T hc hb hx hl hD hi
    fun z hz' => hz z (Finset.mem_sdiff.mp hz').2

include hiso hcomp hdense hc hb hl he in
theorem siteLimit_ball_bound (x : Fin d → ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hD : latticeBall m x ⊆ D) :
    ‖siteLimit ι T x - quasiSite ι T D x‖ ≤ e m :=
  siteLimit_locality ι hiso hcomp hdense T hc hb (hD (center_in_ball m x)) hl he hm
    fun z hz => le_of_not_gt fun h => hz (hD ((mem_latticeBall m x z).mpr h.le))

theorem siteBoxes_cofinal (d : ℕ) : Tendsto (latticeBox d) atTop atTop :=
  tendsto_atTop.mpr ambient_cover_eventually

include hiso hcomp hdense hc hb hl he in
theorem siteLimit_tendsto_boxes (x : Fin d → ℤ) :
    Tendsto (fun n => quasiSite ι T (latticeBox d n) x) atTop (𝓝 (siteLimit ι T x)) :=
  (siteLimit_tendsto ι hiso hcomp hdense T hc hb hl he x).comp (siteBoxes_cofinal d)

end StationaryStates.Common
