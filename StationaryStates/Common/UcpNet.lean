import StationaryStates.Common.UcpClock

/-! Positive-cone closedness for arbitrary nets of operators. The exponential
of each infinite-volume site generator remains UCP at every nonnegative time. -/
noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Topology Matrix.Norms.L2Operator

variable {E : Type} [CStarAlgebra E]

theorem ambientUCP_of_tendsto {I : Type} {l : Filter I} [NeBot l]
    {F : I → E →L[ℂ] E} {L : E →L[ℂ] E} (h : Tendsto F l (𝓝 L))
    (hu : ∀ᶠ i in l, F i 1 = 1 ∧ IsAmbientCP (F i) ∧ ‖F i‖ ≤ 1) :
    L 1 = 1 ∧ IsAmbientCP L ∧ ‖L‖ ≤ 1 := by
  have he (A : E) : Tendsto (fun i => F i A) l (𝓝 (L A)) :=
    ((ContinuousLinearMap.apply ℂ E A).continuous.tendsto _).comp h
  refine ⟨tendsto_nhds_unique (he 1) (tendsto_const_nhds.congr' (hu.mono fun _ hi => hi.1.symm)),
    ?_, le_of_tendsto h.norm (hu.mono fun _ hi => hi.2.2)⟩
  letI : PartialOrder E := CStarAlgebra.spectralOrder E
  letI : StarOrderedRing E := CStarAlgebra.spectralOrderedRing E
  intro r hr M hM
  have ht : Tendsto (fun i => M.map (F i)) l (𝓝 (M.map L)) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => he (M j k)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (hu.mono fun _ hi => hi.2.1 r M hM)

variable {d q : ℕ} (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (T : FiniteSystem d q) (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M) (hg : ∀ Y D x, GKForm (T Y D x))
    {e : ℕ → ℝ} (hl : SystemLocality T e) (he : Tendsto e atTop (𝓝 0))

include hiso hcomp hdense hc hb hg hl he in
theorem siteLimit_flow_ucp (x : Fin d → ℤ) {t : ℝ} (ht : 0 ≤ t) :
    let P := ambientExp (siteLimit ι T x) t
    P 1 = 1 ∧ IsAmbientCP P ∧ ‖P‖ ≤ 1 := by
  refine ambientUCP_of_tendsto (ambientExp_tendsto
    (siteLimit_tendsto ι hiso hcomp hdense T hc hb hl he x) t) ?_
  filter_upwards [eventually_ge_atTop ({x} : Finset (Fin d → ℤ))] with D hD
  exact quasiSite_flow_ucp ι hiso hcomp hdense T hc hb hg
    (show x ∈ D from hD (Finset.mem_singleton_self _)) ht

end StationaryStates.Common
