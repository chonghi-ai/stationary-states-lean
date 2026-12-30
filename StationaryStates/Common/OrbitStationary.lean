import StationaryStates.Common.OrbitComparison
import StationaryStates.Common.UcpInvariantState

/-! Stationarity on the local algebra is equivalent to invariance on all
quasi-local observables. This holds for any continuous complex functional. -/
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
    {T : FiniteSystem d q} (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M)
    {e : ℕ → ℝ} (hl : SystemLocality T e)
    (he : Tendsto e atTop (𝓝 0))
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (he0 : ∀ j, 0 ≤ e j)
    (ho : OrbitCauchy T) (hg : ∀ Y D x, GKForm (T Y D x))
    {r n : ℕ}
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hM : 2 ≤ M)
    (K c : ℝ) (hK : 0 < K) (hct : 0 < c)
    (hdecay : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c*j))

include hiso hcomp hdense hc hb hl hs h1 he0 hg hq hd hM hK hct hdecay

theorem infiniteFlow_stationary_invariant (ν : E →L[ℂ] ℂ)
    (hstat : ∀ r A, ν (latticeGenerator ι T (ι r A)) = 0) :
    ∀ t : ℝ, 0 ≤ t → ∀ x, ν (infiniteFlow ι hiso hcomp ho hg hq t x) = ν x := by
  intro t ht x
  have hcmp := infiniteFlow_compare ι hiso hcomp hdense hc hb hl hs h1 he0 ho hg hq hd hM
    K c hK hct hdecay (fun _ => ν) (C := ‖ν‖) (fun _ _ => le_rfl)
    (fun _ => continuousOn_const) (fun r A u _ => by
      rw [hstat r A]
      exact (hasDerivAt_const u (ν (ι r A))).hasDerivWithinAt) ht
  exact DFunLike.congr_fun hcmp.symm x

theorem infiniteFlow_stationary_iff (ν : E →L[ℂ] ℂ) :
    (∀ r A, ν (latticeGenerator ι T (ι r A)) = 0) ↔
      ∀ t : ℝ, 0 ≤ t → ∀ x, ν (infiniteFlow ι hiso hcomp ho hg hq t x) = ν x :=
  ⟨infiniteFlow_stationary_invariant ι hiso hcomp hdense hc hb hl hs h1 he0 ho hg hq hd hM
      K c hK hct hdecay ν,
    infiniteFlow_invariant_stationary ι hiso hcomp hdense hc hb ho hg hq hl hs h1 he0 hd
      K c hK hct hdecay ν⟩

theorem infiniteFlow_stationary_series_iff (ν : E →L[ℂ] ℂ) :
    (∀ r A, HasSum (fun x => ν (siteLimit ι T x (ι r A))) 0) ↔
      ∀ t : ℝ, 0 ≤ t → ∀ x, ν (infiniteFlow ι hiso hcomp ho hg hq t x) = ν x := by
  rw [← infiniteFlow_stationary_iff ι hiso hcomp hdense hc hb hl hs h1 he0 ho hg hq hd hM
    K c hK hct hdecay ν]
  have hm := decay_moment d K c hK hct e he0 hdecay
  have ht (r A) : HasSum (fun x => ν (siteLimit ι T x (ι r A)))
      (ν (latticeGenerator ι T (ι r A))) :=
    ν.hasSum (latticeGenerator_summable ι hiso hcomp hdense T hc hb hl
      (siteWeight_tendsto d e he0 hm) hs h1 he0 hm hd r A).hasSum
  exact ⟨fun h r A => (ht r A).unique (h r A), fun h r A => h r A ▸ ht r A⟩

end StationaryStates.Common
