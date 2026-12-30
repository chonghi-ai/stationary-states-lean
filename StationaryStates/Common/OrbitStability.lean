import StationaryStates.Common.OrbitBoundary
import StationaryStates.Common.OrbitSplit
import StationaryStates.Common.OrbitDepth

/-! The generator error is uniform along the moving finite orbit.
No generator-domain statement about the infinite-volume orbit is used. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n : ℕ, Set.range (ι n)))
    (T : FiniteSystem d q) (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M)
    {e : ℕ → ℝ} (hl : SystemLocality T e)
    (he : Tendsto e atTop (𝓝 0))
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (he0 : ∀ j, 0 ≤ e j)
    (hg : ∀ Y D x, GKForm (T Y D x))
    {r n : ℕ}
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hM : 2 ≤ M)
    (K c : ℝ) (hK : 0 < K) (hct : 0 < c)
    (hdecay : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c*j))

include hiso hcomp hdense hc hb hl hs h1 he0 hg hq hd hM

theorem orbit_bulk_bound (hsumm : Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0))
    (hm : 1 ≤ logCutoff n) (hk : 1 ≤ bulkSteps d n)
    (hsize : r + 2 * logCutoff n * bulkSteps d n ≤ n)
    (A : LocalObs (latticeBox d r) q) {t u : ℝ} (hu : u ∈ Set.Icc 0 t) :
    let B := ambientFlow ι T n u (ι r A)
    ‖latticeGenerator ι T B - ambientGenerator ι T n B‖ ≤ bulkDelta d M t e n * ‖A‖ := by
  intro B
  have h₀ := siteWeight_tendsto d e he0 hsumm
  obtain ⟨hmn, hr⟩ := boundary_radii _ _ _ _ hk hsize
  have hB : B = ι n (interiorTrajectory T A n hr u) :=
    ambientFlow_trajectory ι hiso hcomp hdense T hc hb hr A u
  rw [hB, bulkDelta]
  refine orbit_three_charges ι hiso hcomp hdense T hc hb hl h₀ hs h1 he0 hsumm hd hm hmn
    _ _ _ (orbit_interior_norm T hg hq hr A hu.1) ?_
  intro y hy
  rw [← hB]
  exact orbit_boundary_site ι hiso hcomp hdense T hc hb hl h₀ hs h1 he0 hg hq
    (by linarith only [hM]) hm hk hsize y hy A hu

include hK hct hdecay

theorem orbit_bulk_eventually (A : LocalObs (latticeBox d r) q) (t₀ : ℝ) :
    ∀ᶠ H : ℕ in atTop, r ≤ H ∧ ∀ u ∈ Set.Icc 0 t₀,
      let B := ambientFlow ι T H u (ι r A)
      ‖latticeGenerator ι T B - ambientGenerator ι T H B‖ ≤ bulkDelta d M t₀ e H * ‖A‖ := by
  filter_upwards [orbit_bulk_depth d r hd] with H h
  obtain ⟨hm,hk,hsize⟩ := h
  exact ⟨(boundary_radii _ _ _ _ hk hsize).2, fun _ hu =>
    orbit_bulk_bound ι hiso hcomp hdense T hc hb hl hs h1 he0 hg hq hd hM
      (decay_moment d K c hK hct e he0 hdecay) hm hk hsize A hu⟩

theorem orbit_bulk_uniform (A : LocalObs (latticeBox d r) q) (t₀ : ℝ) :
    TendstoUniformlyOn (fun H u =>
      let B := ambientFlow ι T H u (ι r A)
      latticeGenerator ι T B - ambientGenerator ι T H B)
      (fun _ => 0) atTop (Set.Icc 0 t₀) := by
  let t := max 1 t₀
  have hzero : Tendsto (fun H => bulkDelta d M t e H * ‖A‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (orbit_delta_tendsto d hd M t hM (le_max_left _ _) K c hK hct e he0 hdecay).mul_const ‖A‖
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [orbit_bulk_eventually ι hiso hcomp hdense T hc hb hl hs h1 he0 hg hq hd hM
    K c hK hct hdecay A t, hzero.eventually (gt_mem_nhds hε)] with H hH h
  intro u hu
  rw [dist_zero_left]
  exact (hH.2 u ⟨hu.1, hu.2.trans (le_max_right _ _)⟩).trans_lt h

end StationaryStates.Common
