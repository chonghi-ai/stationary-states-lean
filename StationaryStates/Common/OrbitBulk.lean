import StationaryStates.Common.OrbitBulkPoint
import StationaryStates.Common.QuasiInclusion

/-! A Lemma 7.2. The volume threshold is uniform over all observables on
the prescribed growing inner box, all observation times and stationary states.
The exterior charge is an absolutely summable series over the full complement. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q]
variable {T : FiniteSystem d q} (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M) {e : ℕ → ℝ} (hl : SystemLocality T e)
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (he0 : ∀ j, 0 ≤ e j)
    (hg : ∀ Y D x, GKForm (T Y D x))
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hM : 2 ≤ M)
    (K c : ℝ) (hK : 0 < K) (hct : 0 < c)
    (hdecay : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c*j))

def QuasiBulk (T : FiniteSystem d q) (t₀ : ℝ) (δ : ℕ → ℝ) : Prop :=
  let ι := quasiInclusion d q
  (∀ n, 0 ≤ δ n) ∧
  (∀ p : ℝ, Tendsto (fun n : ℕ => (n : ℝ)^p * δ n) atTop (𝓝 0)) ∧
  ∀ᶠ n : ℕ in atTop,
    let m := logCutoff n
    let k := bulkSteps d n
    let r := n - 2*m*k
    let I := bulkInterior d n
    1 ≤ m ∧ 1 ≤ k ∧ 2*m*k ≤ n ∧
    ∀ A : LocalObs (latticeBox d r) q,
      (∀ u ∈ Set.Icc 0 t₀, let B := ambientFlow ι T n u (ι r A)
        Summable (fun y : {x // x ∉ I} => ‖siteLimit ι T y.val B‖) ∧
        (∑ x ∈ I, ‖(quasiSite ι T (latticeBox d n) x - siteLimit ι T x) B‖) +
          (∑' y : {x // x ∉ I}, ‖siteLimit ι T y.val B‖) ≤ δ n * ‖A‖) ∧
      (∀ ν : QuasiLocal d q →L[ℂ] ℂ, ‖ν‖ ≤ 1 →
        (∀ X B, ν (latticeGenerator ι T (regionToAmbient ι X B)) = 0) →
        ∀ s ∈ Set.Icc 0 t₀, ‖ν (ambientFlow ι T n s (ι r A)) - ν (ι r A)‖ ≤
          s * δ n * ‖A‖)

include hc hb hl hs h1 he0 hg hq hd hM hK hct hdecay

set_option maxHeartbeats 800000 in
theorem quasiBulk_of_system (t₀ : ℝ) (ht : 1 ≤ t₀) :
    QuasiBulk T t₀ (bulkDelta d M t₀ e) := by
  let ι := quasiInclusion d q
  have hdense := quasiInclusion_dense d q
  have hmom := decay_moment d K c hK hct e he0 hdecay
  have hdec (p : ℝ) := bulk_delta_decay d hd M t₀ hM ht K c hK hct e he0 hdecay p
  refine ⟨fun n => ((hdec 0).1 n).2, fun p => (hdec p).2, ?_⟩
  filter_upwards [bulkSteps_bounds d hd, bulk_depth_eventually d hd] with n h k
  have hk := h.1.trans h.2.1
  have hn := (full_depth_size n (logCutoff n) (bulkSteps d n) k.1).le
  exact ⟨h.1,hk,k.1,fun A =>
    ⟨fun _ hu => orbit_opbulk_point ι quasiInclusion_norm quasiInclusion_comp hdense T
      hc hb hl hs h1 he0 hg hq hd hM hmom h.1 hk hn A hu,
    fun ν hν hstat _ hs' => orbit_bulk_scalar ι quasiInclusion_norm quasiInclusion_comp hdense T
      hc hb hl hs h1 he0 hg hq hd hM hmom h.1 hk hn A ν hν hstat hs'⟩⟩

end StationaryStates.Common
