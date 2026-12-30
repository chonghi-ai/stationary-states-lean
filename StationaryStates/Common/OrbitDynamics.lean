import StationaryStates.Common.OrbitRegions
import StationaryStates.Common.QuasiInclusion

/-! Proposition 2.4 in the concrete completion. The finite and infinite
generators are specified by the same system. All site sums are justified on
every finite region, and the derivative at zero is on the right. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q]

def QuasiDynamics (T : FiniteSystem d q)
    (P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q) : Prop :=
  let ι := quasiInclusion d q
  (∀ B t₀, 0 ≤ t₀ → TendstoUniformlyOn (fun H t => ambientFlow ι T H t B)
    (fun t => P t B) atTop (Set.Icc 0 t₀)) ∧
  (∀ (X : Finset (Fin d → ℤ)) (A : LocalObs X q) (t₀ : ℝ), 0 ≤ t₀ → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ H : ℕ in atTop, ∃ hX : X ⊆ latticeBox d H, ∀ t ∈ Set.Icc 0 t₀,
    ‖ι H (opExp t (∑ x ∈ bulkInterior d H, T (latticeBox d H) (latticeBox d H) x)
      (regionEmbed hX q A)) - P t (regionToAmbient ι X A)‖ < ε) ∧
  (P 0 = ContinuousLinearMap.id ℂ (QuasiLocal d q)) ∧
  (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → P (s+t) = (P s).comp (P t)) ∧
  (∀ B, ContinuousOn (fun t => P t B) (Set.Ici 0)) ∧
  (∀ t : ℝ, 0 ≤ t → P t 1 = 1 ∧ IsAmbientCP (P t) ∧ ‖P t‖ ≤ 1) ∧
  (∀ x, Tendsto (fun D => quasiSite ι T D x) atTop (𝓝 (siteLimit ι T x))) ∧
  (∀ X A, let B := regionToAmbient ι X A
    Summable (fun x => ‖siteLimit ι T x B‖) ∧
    HasSum (fun x => siteLimit ι T x B) (latticeGenerator ι T B) ∧
    HasDerivWithinAt (fun t => P t B) (latticeGenerator ι T B) (Set.Ici 0) 0) ∧
  (∀ ν : QuasiLocal d q →L[ℂ] ℂ,
    (∀ X A, ν (latticeGenerator ι T (regionToAmbient ι X A)) = 0) ↔
      ∀ t : ℝ, 0 ≤ t → ∀ B, ν (P t B) = ν B)

variable {T : FiniteSystem d q} (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M) {e : ℕ → ℝ} (hl : SystemLocality T e)
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (he0 : ∀ j, 0 ≤ e j)
    (ho : OrbitCauchy T) (hg : ∀ Y D x, GKForm (T Y D x))
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hM : 2 ≤ M)
    (K c : ℝ) (hK : 0 < K) (hct : 0 < c)
    (hdecay : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c*j))

include hc hb hl hs h1 he0 hd hM hK hct hdecay

set_option maxHeartbeats 1200000 in
theorem quasiDynamics_of_system :
    QuasiDynamics T
      (infiniteFlow (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp ho hg hq) := by
  let ι := quasiInclusion d q
  have hi : ∀ n A, ‖ι n A‖ = ‖A‖ := quasiInclusion_norm
  have hj : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A := quasiInclusion_comp
  have hdense := quasiInclusion_dense d q
  have he := siteWeight_tendsto d e he0 (decay_moment d K c hK hct e he0 hdecay)
  exact ⟨fun B _ ht => ambientFlow_uniform ι hi hj hdense hc hb ho hg hq B ht,
    fun X A _ ht _ hε => infiniteFlow_region_epsilon ι hi hj hdense hc hb ho hg hq X A ht hε,
    infiniteFlow_zero ι hi hj ho hg hq hdense,
    fun _ _ hu ht => infiniteFlow_add ι hi hj ho hg hq hdense hu ht,
    infiniteFlow_continuousOn ι hi hj ho hg hq hdense,
    fun _ ht => infiniteFlow_ucp ι hi hj ho hg hq hdense ht,
    siteLimit_tendsto ι hi hj hdense T hc hb hl he,
    infiniteFlow_region_generator ι hi hj hdense hc hb hl hs h1 he0 ho hg hq hd
      K c hK hct hdecay,
    infiniteFlow_region_stationary ι hi hj hdense hc hb hl hs h1 he0 ho hg hq hd hM
      K c hK hct hdecay⟩

end StationaryStates.Common
