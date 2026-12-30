import StationaryStates.Common.OrbitMeanDecay
import StationaryStates.Common.OrbitBanach

/-! Approximate every translate of an origin test simultaneously in
all concentric boxes containing the doubled ball. -/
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

def defectSet (ν : QuasiLocal d q →L[ℂ] ℂ) (U : QuasiLocal d q) (h : ℝ) :
    Set (Fin d → ℤ) := {x | h ≤ ‖ν (latticeShift (quasiInclusion d q) x U)‖}

def ShiftedSiteApprox (T : FiniteSystem d q) (U : QuasiLocal d q) (a ε : ℝ) (n N : ℕ) :
    Prop :=
  let ι := quasiInclusion d q
  let D := latticeBox d N
  ∀ x ∈ latticeBox d n, ∃ B : LocalObs D q, ‖B‖ = a ∧
    ‖ι N (T D D x B) - latticeShift ι x U‖ < ε

include hp hc hb hcov in
theorem QuasiDynamics.siteApprox {r : ℕ} (A : LocalObs (latticeBox d r) q)
    {ε : ℝ} (hε : 0 < ε) :
    let ι := quasiInclusion d q
    ∀ᶠ n : ℕ in atTop, ∀ N, 2*n ≤ N →
      ShiftedSiteApprox T (siteLimit ι T 0 (ι r A)) ‖A‖ ε n N := by
  intro ι
  have h₀ : Tendsto (fun D => quasiSite ι T D 0 (ι r A)) atTop
      (𝓝 (siteLimit ι T 0 (ι r A))) :=
    ((ContinuousLinearMap.apply ℂ (QuasiLocal d q) (ι r A)).continuous.tendsto _).comp
      (hp.2.2.2.2.2.2.1 0)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h₀ _ hε)
  filter_upwards [halfBox_subset Y,eventually_ge_atTop r] with n hn hr N hN
  intro x hx
  let D := latticeBox d N
  have hsub : Y ⊆ shiftRegion (-x) D := (shiftRegion_inv x Y).symm.subset.trans
    (shiftRegion_mono (-x) ((hn x hx).trans (latticeBox_mono hN)))
  obtain ⟨B,hB,hnorm⟩ := halfBox_shift_rep hx A
  let C := regionEmbed (latticeBox_mono (show n+r ≤ N by omega)) q B
  have hC : ι N C = latticeShift ι x (ι r A) := (quasiInclusion_comp
    (show n+r ≤ N by omega) B).trans hB
  have hx' : x ∈ D := latticeBox_mono (show n ≤ N by omega) hx
  have hz : 0 ∈ shiftRegion (-x) D := by
    rw [shiftRegion_mem,zero_sub,neg_neg]
    exact hx'
  refine ⟨C,?_,?_⟩
  · rw [← quasiInclusion_norm N C,hC, latticeShift_norm ι quasiInclusion_norm
      quasiInclusion_comp (quasiInclusion_dense d q), quasiInclusion_norm]
  · have he := quasiSite_shift ι quasiInclusion_norm quasiInclusion_comp
      (quasiInclusion_dense d q) T hc hb hcov x hz (ι r A)
    rw [zero_add,shiftRegion_recover] at he
    rw [← quasiSite_apply ι quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
      T hc hb hx' (Finset.Subset.refl D) C,hC,← he,← map_sub,latticeShift_norm ι
      quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q),← dist_eq_norm]
    exact hY _ hsub

end StationaryStates.Common
