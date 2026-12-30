import StationaryStates.Common.ShiftSites
import StationaryStates.Common.ShiftGroup
import StationaryStates.Common.SiteLimitFar

/-! Translation permutes the full site net and then reindexes the absolutely convergent lattice sum. -/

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
    {e : ℕ → ℝ} (hl : SystemLocality T e)
    (he : Tendsto e atTop (𝓝 0))
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (he0 : ∀ j, 0 ≤ e j)
    (hsumm : Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0))
    (hd : 1 ≤ d)
    (hcov : SystemShift T)

include hiso hcomp hdense hc hb hcov

theorem quasiSite_shift (v : Fin d → ℤ) {D : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (hx : x ∈ D) (A : E) :
    latticeShift ι v (quasiSite ι T D x A) =
      quasiSite ι T (shiftRegion v D) (x+v) (latticeShift ι v A) := by
  have h : (latticeShift ι v).comp (quasiSite ι T D x) =
      (quasiSite ι T (shiftRegion v D) (x+v)).comp (latticeShift ι v) := by
    apply denseBoxes_ext_above ι hcomp hdense D
    intro n hD B
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      quasiSite_apply ι hiso hcomp hdense T hc hb hx hD,
      latticeShift_box ι hiso hcomp hdense, latticeShift_box ι hiso hcomp hdense,
      quasiSite_region ι hiso hcomp hdense T hc hb (shiftRegion_add_mem v hx)
        (shiftRegion_mono v hD), hcov v _ _ hD x hx B]
  exact DFunLike.congr_fun h A

include hl he

theorem siteLimit_shift (v x : Fin d → ℤ) (A : E) :
    latticeShift ι v (siteLimit ι T x A) = siteLimit ι T (x+v) (latticeShift ι v A) := by
  have h₁ := ((latticeShift ι v).continuous.tendsto _).comp
    (siteLimit_apply_tendsto ι hiso hcomp hdense T hc hb hl he x A)
  have h₂ := (siteLimit_apply_tendsto ι hiso hcomp hdense T hc hb hl he (x+v)
    (latticeShift ι v A)).comp (shiftRegion_cofinal v)
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards [eventually_ge_atTop ({x} : Finset (Fin d → ℤ))] with D hD
  exact (quasiSite_shift ι hiso hcomp hdense T hc hb hcov v
    (show x ∈ D from hD (Finset.mem_singleton_self _)) A).symm

include hs h1 he0 hsumm hd in
theorem latticeGenerator_shift (v : Fin d → ℤ) (Y : Finset (Fin d → ℤ)) (A : LocalObs Y q) :
    latticeShift ι v (latticeGenerator ι T (regionToAmbient ι Y A)) =
      latticeGenerator ι T (latticeShift ι v (regionToAmbient ι Y A)) := by
  obtain ⟨n,hY⟩ := ambient_cover Y
  rw [regionToAmbient_eq ι hcomp hY]
  let B := ι n (regionEmbed hY q A)
  have hsum := latticeGenerator_summable ι hiso hcomp hdense T hc hb hl he hs h1 he0 hsumm hd n
    (regionEmbed hY q A)
  change latticeShift ι v (∑' x, siteLimit ι T x B) = ∑' x, siteLimit ι T x (latticeShift ι v B)
  rw [ContinuousLinearMap.map_tsum _ hsum]
  simp only [siteLimit_shift ι hiso hcomp hdense T hc hb hl he hcov v]
  exact (Equiv.addRight v).tsum_eq (fun x => siteLimit ι T x (latticeShift ι v B))

end StationaryStates.Common
