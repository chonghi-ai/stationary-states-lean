import StationaryStates.Common.OrbitStationary
import StationaryStates.Common.OrbitUnique
import StationaryStates.Common.OrbitSemigroup
import StationaryStates.Common.UcpFlow

/-! Every finite region represents a local observable. Box membership is
used only to apply the finite-volume estimates. -/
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

include hcomp in
theorem forall_region_iff (p : E → Prop) :
    (∀ X A, p (regionToAmbient ι X A)) ↔ (∀ n A, p (ι n A)) := by
  constructor
  · intro h n A
    rw [← regionToAmbient_box ι hcomp n A]
    exact h _ _
  · intro h X A
    obtain ⟨n,hn⟩ := ambient_cover X
    rw [regionToAmbient_eq ι hcomp hn]
    exact h _ _

include hiso hcomp hdense hc hb in
theorem ambientFlow_region {X : Finset (Fin d → ℤ)} (hX : X ⊆ latticeBox d n)
    (A : LocalObs X q) (t : ℝ) :
    ambientFlow ι T n t (regionToAmbient ι X A) =
      ι n (opExp t (∑ x ∈ bulkInterior d n, T (latticeBox d n) (latticeBox d n) x)
        (regionEmbed hX q A)) := by
  rw [regionToAmbient_eq ι hcomp hX, ambientFlow_apply ι hiso hcomp hdense T hc hb le_rfl]

include hiso hcomp hdense hc hb ho hg hq in
theorem infiniteFlow_region_epsilon (X : Finset (Fin d → ℤ)) (A : LocalObs X q)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∃ hX : X ⊆ latticeBox d H, ∀ t ∈ Set.Icc 0 t₀,
    ‖ι H (opExp t (∑ x ∈ bulkInterior d H, T (latticeBox d H) (latticeBox d H) x)
      (regionEmbed hX q A)) - infiniteFlow ι hiso hcomp ho hg hq t (regionToAmbient ι X A)‖ < ε := by
  have h := Metric.tendstoUniformlyOn_iff.mp
    (ambientFlow_uniform ι hiso hcomp hdense hc hb ho hg hq (regionToAmbient ι X A) ht₀) ε hε
  filter_upwards [ambient_cover_eventually X, h] with H hX hH
  refine ⟨hX, ?_⟩
  intro t ht
  have hu := hH t ht
  rw [dist_comm, dist_eq_norm, ambientFlow_region ι hiso hcomp hdense hc hb hX] at hu
  exact hu

include hiso hcomp hdense hc hb hl hs h1 he0 hg hq hd hM hK hct hdecay

omit hM in
theorem infiniteFlow_region_generator (X : Finset (Fin d → ℤ)) (A : LocalObs X q) :
    let B := regionToAmbient ι X A
    Summable (fun x => ‖siteLimit ι T x B‖) ∧
    HasSum (fun x => siteLimit ι T x B) (latticeGenerator ι T B) ∧
    HasDerivWithinAt (fun t => infiniteFlow ι hiso hcomp ho hg hq t B)
      (latticeGenerator ι T B) (Set.Ici 0) 0 := by
  obtain ⟨n,hn⟩ := ambient_cover X
  rw [regionToAmbient_eq ι hcomp hn]
  have hm := decay_moment d K c hK hct e he0 hdecay
  have hsum := latticeGenerator_abs ι hiso hcomp hdense T hc hb hl
    (siteWeight_tendsto d e he0 hm) hs h1 he0 hm hd n (regionEmbed hn q A)
  exact ⟨hsum, hsum.of_norm.hasSum, infiniteFlow_generator ι hiso hcomp hdense hc hb ho hg hq
    hl hs h1 he0 hd K c hK hct hdecay _ _⟩

theorem infiniteFlow_region_stationary (ν : E →L[ℂ] ℂ) :
    (∀ X A, ν (latticeGenerator ι T (regionToAmbient ι X A)) = 0) ↔
      ∀ t : ℝ, 0 ≤ t → ∀ x, ν (infiniteFlow ι hiso hcomp ho hg hq t x) = ν x := by
  rw [forall_region_iff ι hcomp (fun B => ν (latticeGenerator ι T B) = 0)]
  exact infiniteFlow_stationary_iff ι hiso hcomp hdense hc hb hl hs h1 he0 ho hg hq hd hM
    K c hK hct hdecay ν

end StationaryStates.Common
