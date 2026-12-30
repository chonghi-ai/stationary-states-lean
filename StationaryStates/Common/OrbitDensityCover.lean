import StationaryStates.Common.OrbitMeanSite
import StationaryStates.Common.OrbitWeak

/-! A Proposition 7.5. Weak-star compactness converts vanishing on a
family of observables into a finite cover at each positive threshold. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q] {T : FiniteSystem d q} {β : ℝ}
    {Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ}
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (hp : QuasiDynamics T P) (ht : QuasiTranslation P)
    (hc : SystemCompatible T) {M : ℝ} (hb : SystemBound T M) (hcov : SystemShift T)

def SparseDefect (ν : QuasiLocal d q →L[ℂ] ℂ) (U : QuasiLocal d q) : Prop :=
  ∀ h : ℝ, 0 < h → UpperBanachZero (defectSet ν U h)

theorem SparseDefect.shift {U : QuasiLocal d q} (hu : SparseDefect ν U) (v : Fin d → ℤ) :
    SparseDefect ν (latticeShift (quasiInclusion d q) v U) := by
  intro h hh
  apply ((hu h hh).translate v).mono
  intro x hx
  change h ≤ ‖ν (latticeShift _ x (latticeShift _ v U))‖ at hx
  rw [latticeShift_add _ quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)] at hx
  exact hx

theorem compact_quasiStates (d q : ℕ) [NeZero q] :
    IsCompact {ξ : WeakDual ℂ (QuasiLocal d q) | QuasiState (WeakDual.toStrongDual ξ)} := by
  apply (WeakDual.isCompact_closedBall ℂ (0 : StrongDual ℂ (QuasiLocal d q)) 1).of_isClosed_subset
  · change IsClosed ({ξ : WeakDual ℂ (QuasiLocal d q) | ξ 1 = 1} ∩
      {ξ : WeakDual ℂ (QuasiLocal d q) | ∀ A, 0 ≤ ξ (star A * A)})
    apply (isClosed_eq (quasiWeak_eval 1) continuous_const).inter
    rw [Set.setOf_forall]
    exact isClosed_iInter fun A => isClosed_le continuous_const (quasiWeak_eval (star A * A))
  · intro ξ hξ
    rw [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right]
    exact QuasiState.norm_le_one hξ

theorem sparseDefect_of_cover (hν : QuasiState ν) (G : QuasiLocal d q)
    (hG : ∀ ω : QuasiLocal d q →L[ℂ] ℂ, QuasiState ω →
      (∀ U, SparseDefect ν U → ω U = 0) → ω G = 0) : SparseDefect ν G := by
  classical
  intro h hh
  let K := {ξ : WeakDual ℂ (QuasiLocal d q) | QuasiState (WeakDual.toStrongDual ξ)} ∩
    {ξ : WeakDual ℂ (QuasiLocal d q) | h ≤ ‖ξ G‖}
  have hk : IsCompact K := (compact_quasiStates d q).inter_right
    (isClosed_le continuous_const (quasiWeak_eval G).norm)
  let I := {U : QuasiLocal d q // SparseDefect ν U} × {c : ℝ // 0 < c}
  let O := fun i : I => {ξ : WeakDual ℂ (QuasiLocal d q) | i.2.val < ‖ξ i.1.val‖}
  have ho (i : I) : IsOpen (O i) := isOpen_lt continuous_const (quasiWeak_eval i.1.val).norm
  have hcover : K ⊆ ⋃ i, O i := by
    intro ξ hξ
    by_contra hn
    have hz : ξ G = 0 := by
      apply hG (WeakDual.toStrongDual ξ) hξ.1
      intro U hu
      by_contra hne
      have hp : 0 < ‖ξ U‖ := norm_pos_iff.mpr hne
      let i : I := (⟨U,hu⟩,⟨_,half_pos hp⟩)
      exact hn (Set.mem_iUnion.mpr ⟨i,half_lt_self hp⟩)
    have hle : h ≤ ‖ξ G‖ := hξ.2
    rw [hz,norm_zero] at hle
    exact hh.not_ge hle
  obtain ⟨J,hJ⟩ := hk.elim_finite_subcover O ho hcover
  apply (upperBanachZero_biUnion J (fun i => defectSet ν i.1.val i.2.val)
    (fun i _ => i.1.property i.2.val i.2.property)).mono
  intro x hx
  let ξ := StrongDual.toWeakDual (ν.comp (latticeShift (quasiInclusion d q) x))
  have hξ : ξ ∈ K := ⟨hν.shifted x,hx⟩
  obtain ⟨i,hi,hlt⟩ := Set.mem_iUnion₂.mp (hJ hξ)
  change i.2.val < ‖ξ i.1.val‖ at hlt
  exact Set.mem_iUnion₂.mpr ⟨i,hi,hlt.le⟩

end StationaryStates.Common
