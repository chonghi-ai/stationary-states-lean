import StationaryStates.Common.OrbitEquivariance
import StationaryStates.Common.OrbitDynamics

/-! The uniqueness and translation statements on the actual completion.
The comparison semigroup needs no positivity assumption. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q]
variable {T : FiniteSystem d q} (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M) {e : ℕ → ℝ} (hl : SystemLocality T e)
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (he0 : ∀ j, 0 ≤ e j)
    (ho : OrbitCauchy T) (hg : ∀ Y D x, GKForm (T Y D x))
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hM : 2 ≤ M)
    (K c : ℝ) (hK : 0 < K) (hct : 0 < c)
    (hdecay : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c*j))

def QuasiUnique (T : FiniteSystem d q) (P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q) : Prop :=
  let ι := quasiInclusion d q
  ∀ Q : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q,
    Q 0 = ContinuousLinearMap.id ℂ (QuasiLocal d q) →
    (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → Q (t+s) = (Q t).comp (Q s)) →
    (∀ t : ℝ, 0 ≤ t → ‖Q t‖ ≤ 1) →
    (∀ B, ContinuousOn (fun t => Q t B) (Set.Ici 0)) →
    (∀ X A, let B := regionToAmbient ι X A
      HasDerivWithinAt (fun t => Q t B) (latticeGenerator ι T B) (Set.Ici 0) 0) →
    ∀ t : ℝ, 0 ≤ t → Q t = P t

def QuasiTranslation (P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q) : Prop :=
  let α := latticeShift (quasiInclusion d q)
  (∀ (v : Fin d → ℤ) (t : ℝ), 0 ≤ t → ∀ B, P t (α v B) = α v (P t B)) ∧
  (∀ ν : QuasiLocal d q →L[ℂ] ℂ, (∀ v B, ν (α v B) = ν B) →
    ∀ t : ℝ, 0 ≤ t → ∀ v B, ν (P t (α v B)) = ν (P t B))

theorem QuasiUnique.eq {P Q : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (hu : QuasiUnique T P) (hQ : QuasiDynamics T Q) (t : ℝ) (ht : 0 ≤ t) :
    Q t = P t := by
  obtain ⟨_,_,hz,ha,hct,huq,_,hd,_⟩ := hQ
  exact hu Q hz ha (fun u hp => (huq u hp).2.2) hct (fun X A => (hd X A).2.2) t ht

include hc hb hl hs h1 he0 ho hg hq hd hM hK hct hdecay

theorem quasiUnique_of_system :
    QuasiUnique T
      (infiniteFlow (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp ho hg hq) := by
  let ι := quasiInclusion d q
  intro Q hz ha hQ hcont hgen
  refine infiniteFlow_unique ι quasiInclusion_norm quasiInclusion_comp
    (quasiInclusion_dense d q) hc hb hl hs h1 he0 ho hg hq hd hM
    K c hK hct hdecay Q hz ha hQ hcont ?_
  intro n A
  rw [← regionToAmbient_box ι quasiInclusion_comp n A]
  exact hgen _ A

theorem quasiTranslation_of_system (hcov : SystemShift T) :
    QuasiTranslation
      (infiniteFlow (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp ho hg hq) := by
  let ι := quasiInclusion d q
  have hdense := quasiInclusion_dense d q
  exact ⟨fun v _ ht => infiniteFlow_shift ι quasiInclusion_norm quasiInclusion_comp hdense
    hc hb hl hs h1 he0 ho hg hq hd hM K c hK hct hdecay hcov v ht,
    fun ν hν _ ht => infiniteFlow_preserves_translations ι quasiInclusion_norm
      quasiInclusion_comp hdense hc hb hl hs h1 he0 ho hg hq hd hM K c hK hct hdecay
      hcov ν hν ht⟩

end StationaryStates.Common
