import StationaryStates.Common.OrbitBulkCharges
import StationaryStates.Common.OrbitInterpolation

/-! Pointwise A (opbulk) and its scalar consequence at the full inner radius. -/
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

theorem orbit_opbulk_point (hsumm : Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0))
    (hm : 1 ≤ logCutoff n) (hk : 1 ≤ bulkSteps d n)
    (hsize : r + 2 * logCutoff n * bulkSteps d n ≤ n)
    (A : LocalObs (latticeBox d r) q) {t u : ℝ} (hu : u ∈ Set.Icc 0 t) :
    let B := ambientFlow ι T n u (ι r A)
    Summable (fun y : {x // x ∉ bulkInterior d n} => ‖siteLimit ι T y.val B‖) ∧
    (∑ x ∈ bulkInterior d n, ‖(quasiSite ι T (latticeBox d n) x - siteLimit ι T x) B‖) +
    (∑' y : {x // x ∉ bulkInterior d n}, ‖siteLimit ι T y.val B‖) ≤
      bulkDelta d M t e n * ‖A‖ := by
  intro B
  have h₀ := siteWeight_tendsto d e he0 hsumm
  obtain ⟨hmn, hr⟩ := boundary_radii _ _ _ _ hk hsize
  have hB : B = ι n (interiorTrajectory T A n hr u) :=
    ambientFlow_trajectory ι hiso hcomp hdense T hc hb hr A u
  rw [hB, bulkDelta]
  refine orbit_all_charges ι hiso hcomp hdense T hc hb hl h₀ hs h1 he0 hsumm hd hm hmn
    _ _ _ (orbit_interior_norm T hg hq hr A hu.1) ?_
  intro y hy
  rw [← hB]
  exact orbit_boundary_site ι hiso hcomp hdense T hc hb hl h₀ hs h1 he0 hg hq
    (by linarith only [hM]) hm hk hsize y hy A hu

theorem orbit_bulk_scalar (hsumm : Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0))
    (hm : 1 ≤ logCutoff n) (hk : 1 ≤ bulkSteps d n)
    (hsize : r + 2 * logCutoff n * bulkSteps d n ≤ n)
    (A : LocalObs (latticeBox d r) q) (ν : E →L[ℂ] ℂ) (hν : ‖ν‖ ≤ 1)
    (hstat : ∀ X B, ν (latticeGenerator ι T (regionToAmbient ι X B)) = 0)
    {t s : ℝ} (hs' : s ∈ Set.Icc 0 t) :
    ‖ν (ambientFlow ι T n s (ι r A)) - ν (ι r A)‖ ≤ s * bulkDelta d M t e n * ‖A‖ := by
  have hr := (boundary_radii _ _ _ _ hk hsize).2
  have hD (u : ℝ) (_hu : u ∈ Set.Ico 0 s) :
      let B := ambientFlow ι T n (s-u) (ι r A)
      HasDerivWithinAt (fun _ : ℝ => ν B) (ν (latticeGenerator ι T B)) (Set.Ici u) u := by
    dsimp only
    rw [ambientFlow_trajectory ι hiso hcomp hdense T hc hb hr,
      ← regionToAmbient_box ι hcomp, hstat]
    exact (hasDerivAt_const u _).hasDerivWithinAt
  have h := orbit_comparison_bound (fun _ => ν) (C := 1) (fun _ _ => hν)
    (fun _ => continuousOn_const) (ambientGenerator ι T n) (ι r A) (latticeGenerator ι T)
    (bulkDelta d M t e n * ‖A‖) s hs'.1 hD
    (fun _ hu => orbit_bulk_bound ι hiso hcomp hdense T hc hb hl hs h1 he0 hg hq hd hM
      hsumm hm hk hsize A ⟨hu.1, hu.2.trans hs'.2⟩)
  rw [norm_sub_rev, one_mul, mul_comm _ s, ← mul_assoc] at h
  exact h

end StationaryStates.Common
