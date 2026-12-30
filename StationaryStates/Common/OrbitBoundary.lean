import StationaryStates.Common.OrbitBoundaryBall
import StationaryStates.Common.SiteLimitNet
import StationaryStates.Common.UcpAmbient

/-! Ambient boundary bound along the actual interior orbit. -/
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

include hg in
theorem orbit_interior_norm (hq : 1 ≤ q) (hr : r ≤ n) (A : LocalObs (latticeBox d r) q)
    {u : ℝ} (hu : 0 ≤ u) :
    ‖interiorTrajectory T A n hr u‖ ≤ ‖A‖ :=
  ((system_subsum_ucp hg (bulkInterior d n) (latticeBox d n)
    (fun _ => latticeBox d n) id hu).2.2 (regionEmbed (latticeBox_mono hr) q A)).trans_eq
    (regionEmbed_norm _ hq _)

include hiso hcomp hdense hc hb hs h1 he0 hl hg

set_option maxHeartbeats 900000 in
theorem orbit_boundary_finite (hq : 1 ≤ q) (hM : 0 ≤ M)
    (hm : 1 ≤ logCutoff n) (hk : 1 ≤ bulkSteps d n)
    (hsize : r + 2 * logCutoff n * bulkSteps d n ≤ n)
    (y : Fin d → ℤ) (hy : y ∈ bulkBoundary d n)
    (A : LocalObs (latticeBox d r) q) {t u : ℝ} (hu : u ∈ Set.Icc 0 t) :
    let m := logCutoff n
    ‖quasiSite ι T (latticeBall m y) y (ambientFlow ι T n u (ι r A))‖ ≤
      (2 * M * t * ((bulkInterior d n).card : ℝ) * e m +
        M * boundaryWeight d m M t (bulkSteps d n)) * ‖A‖ := by
  intro m
  have hr : r ≤ n := (boundary_radii _ _ _ _ hk hsize).2
  have hnY : n ≤ n+2*m := Nat.le_add_right _ _
  have hY : latticeBall m y ⊆ latticeBox d (n+2*m) :=
    boundary_full_subset n m (Finset.mem_sdiff.mp hy).1
  rw [← hcomp (hr.trans hnY) A, ambientFlow_apply ι hiso hcomp hdense T hc hb hnY,
    quasiSite_apply ι hiso hcomp hdense T hc hb (center_in_ball m y) hY, hiso]
  have h := orbit_ball_boundary T hs h1 hb hM hl he0 hg hm hk hsize y hy A hu
  dsimp only at h
  rw [regionEmbed_norm _ hq A] at h
  exact h

include he

theorem orbit_boundary_site (hq : 1 ≤ q) (hM : 0 ≤ M)
    (hm : 1 ≤ logCutoff n) (hk : 1 ≤ bulkSteps d n)
    (hsize : r + 2 * logCutoff n * bulkSteps d n ≤ n)
    (y : Fin d → ℤ) (hy : y ∈ bulkBoundary d n)
    (A : LocalObs (latticeBox d r) q) {t u : ℝ} (hu : u ∈ Set.Icc 0 t) :
    let m := logCutoff n
    ‖siteLimit ι T y (ambientFlow ι T n u (ι r A))‖ ≤
      ((2 * M * t * ((bulkInterior d n).card : ℝ) + 1) * e m +
        M * boundaryWeight d m M t (bulkSteps d n)) * ‖A‖ := by
  intro m
  let B := ambientFlow ι T n u (ι r A)
  let Q := quasiSite ι T (latticeBall m y) y
  let G := siteLimit ι T y
  have hr : r ≤ n := (boundary_radii _ _ _ _ hk hsize).2
  have hB : ‖B‖ ≤ ‖A‖ := by
    unfold B
    rw [ambientFlow_trajectory ι hiso hcomp hdense T hc hb hr, hiso]
    exact orbit_interior_norm T hg hq hr A hu.1
  have hd : ‖G - Q‖ ≤ e m :=
    siteLimit_ball_bound ι hiso hcomp hdense T hc hb hl he y hm (Finset.Subset.refl _)
  have hqB := orbit_boundary_finite ι hiso hcomp hdense T hc hb hl hs h1 he0 hg hq hM
    hm hk hsize y hy A hu
  calc
    ‖G B‖ = ‖(G-Q) B + Q B‖ := by rw [ContinuousLinearMap.sub_apply, sub_add_cancel]
    _ ≤ ‖(G-Q) B‖ + ‖Q B‖ := norm_add_le _ _
    _ ≤ e m * ‖A‖ + (2 * M * t * ((bulkInterior d n).card : ℝ) * e m +
        M * boundaryWeight d m M t (bulkSteps d n)) * ‖A‖ :=
      add_le_add (((G-Q).le_opNorm B).trans (mul_le_mul hd hB (norm_nonneg _) (he0 _))) hqB
    _ = _ := by ring

end StationaryStates.Common
