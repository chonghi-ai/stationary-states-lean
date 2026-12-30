import StationaryStates.Common.OrbitAttraction
import StationaryStates.Common.OrbitProductInvariant

/-! A Theorem 2.2, Corollary 2.3 and the periodic part of Corollary 2.6,
deduced from attraction and the local derivative criterion. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] {β : ℝ} {τ : QuasiLocal d q → ℝ → QuasiLocal d q}
    {T : FiniteSystem d q} {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {ν : QuasiLocal d q →L[ℂ] ℂ} (h : KMSAttraction β τ T P)

include h

theorem KMSAttraction.cluster (hn : QuasiState ν) (hi : QuasiInvariant ν) :
    (∃ ω, QuasiCluster P ν ω) ∧
      ∀ ω, QuasiCluster P ν ω → QuasiInvariant ω ∧ DenseKMS β τ ω :=
  ⟨quasiCluster_exists h.1 ν,h.2.2 ν hn hi⟩

theorem KMSAttraction.exists : ∃ ω, QuasiInvariant ω ∧ DenseKMS β τ ω := by
  obtain ⟨ν,hn,hi⟩ := quasiState_invariant_exists d q
  obtain ⟨ω,hw⟩ := (h.cluster hn hi).1
  exact ⟨ω,h.2.2 ν hn hi ω hw⟩

theorem KMSAttraction.periodic (hn : QuasiState ν) (hi : QuasiInvariant ν)
    {s : ℝ} (hs : 0 < s) (hf : ∀ A, ν (P s A) = ν A) :
    DenseKMS β τ ν ∧ ∀ t : ℝ, 0 ≤ t → ∀ B, ν (P t B) = ν B := by
  have hk := (h.2.2 ν hn hi ν (quasiCluster_periodic h.1 hs hf)).2
  exact ⟨hk,(h.2.1 ν hk).fixed h.1⟩

theorem KMSAttraction.fixed_iff (hn : QuasiState ν) (hi : QuasiInvariant ν) :
    (∀ t : ℝ, 0 ≤ t → ∀ B, ν (P t B) = ν B) ↔ DenseKMS β τ ν :=
  ⟨fun hf => (h.periodic hn hi one_pos (hf 1 zero_le_one)).1,
    fun hk => (h.2.1 ν hk).fixed h.1⟩

theorem KMSAttraction.stationary_iff (hn : QuasiState ν) (hi : QuasiInvariant ν) :
    (∀ Y A, ν (latticeGenerator (quasiInclusion d q) T
      (regionToAmbient (quasiInclusion d q) Y A)) = 0) ↔ DenseKMS β τ ν :=
  (h.1.2.2.2.2.2.2.2.2 ν).trans (h.fixed_iff hn hi)

theorem KMSAttraction.stationary_site (hn : QuasiState ν) (hi : QuasiInvariant ν) :
    (∀ Y A, ν (latticeGenerator (quasiInclusion d q) T
      (regionToAmbient (quasiInclusion d q) Y A)) = 0) ↔ QuasiSiteStationary T ν :=
  ⟨fun hs => h.2.1 ν ((h.stationary_iff hn hi).mp hs),
    fun hs => (h.1.2.2.2.2.2.2.2.2 ν).mpr (hs.fixed h.1)⟩

end StationaryStates.Common
