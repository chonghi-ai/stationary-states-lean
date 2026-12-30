import StationaryStates.Common.SiteLimitFinite
import StationaryStates.Common.RegionToAmbient

/-! Arbitrary outer regions and comparison in the full operator norm. -/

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

include hiso hcomp hdense hc hb hx in
theorem quasiSite_region (hD : D ⊆ D') (A : LocalObs D' q) :
    quasiSite ι T D x (regionToAmbient ι D' A) = regionToAmbient ι D' (T D' D x A) := by
  obtain ⟨n,hn⟩ := ambient_cover D'
  rw [regionToAmbient_eq ι hcomp hn, quasiSite_apply ι hiso hcomp hdense T hc hb hx (hD.trans hn),
    hc _ _ _ hn hD _ hx, regionToAmbient_eq ι hcomp hn]

include hiso hcomp hdense hc hb hx hl in
theorem quasiSite_locality (hD : D ⊆ D') {i : ℕ} (hi : 1 ≤ i)
    (hz : ∀ z ∈ D' \ D, (i : ℝ) ≤ dist z x) :
    ‖quasiSite ι T D' x - quasiSite ι T D x‖ ≤ e i := by
  have he0 : 0 ≤ e i := (norm_nonneg (T D' D' x - T D' D x).toContinuousLinearMap).trans
    (hl D' D D' hD (Finset.Subset.refl D') x hx i hi hz)
  apply denseBoxes_opNorm_above ι hiso hcomp hdense D' _ _ he0
  intro n hn A
  rw [ContinuousLinearMap.sub_apply, quasiSite_apply ι hiso hcomp hdense T hc hb (hD hx) hn,
    quasiSite_apply ι hiso hcomp hdense T hc hb hx (hD.trans hn), ← map_sub, hiso]
  exact ContinuousLinearMap.le_of_opNorm_le _
    (hl _ D D' hD hn x hx i hi hz) A

include hiso hcomp hdense hc hb hl in
theorem quasiSite_ball (x : Fin d → ℤ) {m : ℕ} (hm : 1 ≤ m) (hD : latticeBall m x ⊆ D) :
    ‖quasiSite ι T D x - quasiSite ι T (latticeBall m x) x‖ ≤ e m :=
  quasiSite_locality ι hiso hcomp hdense T hc hb (center_in_ball m x) hl hD hm fun z hz =>
    le_of_not_gt fun h => (Finset.mem_sdiff.mp hz).2 ((mem_latticeBall m x z).mpr h.le)

include hiso hcomp hdense hc hb hl in
theorem quasiSite_pair (x : Fin d → ℤ) {m : ℕ} (hm : 1 ≤ m)
    (hD : latticeBall m x ⊆ D) (hD' : latticeBall m x ⊆ D') :
    dist (quasiSite ι T D x) (quasiSite ι T D' x) ≤ e m + e m := by
  apply (dist_triangle _ (quasiSite ι T (latticeBall m x) x) _).trans
  rw [dist_comm _ (quasiSite ι T D' x), dist_eq_norm, dist_eq_norm]
  exact add_le_add (quasiSite_ball ι hiso hcomp hdense T hc hb hl x hm hD)
    (quasiSite_ball ι hiso hcomp hdense T hc hb hl x hm hD')

end StationaryStates.Common
