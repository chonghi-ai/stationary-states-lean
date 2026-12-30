import StationaryStates.Common.UcpFar

/-! B Lemma 3.4 in the quasi-local completion. Both norm and real oscillation
bounds hold even without assuming the input self-adjoint. -/
noncomputable section
namespace StationaryStates.Common

open Filter Topology
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q] (T : FiniteSystem d q)
    (hc : SystemCompatible T) {M : ℝ} (hb : SystemBound T M)
    (hs : SystemSupport T) (h1 : SystemKillsOne T)
    {e : ℕ → ℝ} (hl : quasiSiteLocality T e)
    {D Y : Finset (Fin d → ℤ)} {x : Fin d → ℤ} {i : ℕ}
    (hi : 1 ≤ i) (h : ∀ y ∈ Y, (i : ℝ) ≤ dist x y)

def quasiFarEstimate (P : QuasiLocal d q →L[ℂ] QuasiLocal d q) (p : ℝ) (A : QuasiLocal d q) :
    Prop := ‖P A‖ ≤ p * ‖A‖ ∧ ‖P A‖ ≤ p * realOscillation A

def quasiSiteFar (e : ℕ → ℝ) : Prop :=
  let I := quasiInclusion d q
  ∀ (Y : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (i : ℕ), 1 ≤ i →
    (∀ y ∈ Y, (i : ℝ) ≤ dist x y) → ∀ A : LocalObs Y q,
    (∀ D, x ∈ D → quasiFarEstimate (quasiSite I T D x) (e i) (regionToAmbient I Y A)) ∧
      quasiFarEstimate (siteLimit I T x) (e i) (regionToAmbient I Y A)

include hc hb h1 hl in
theorem quasiSiteLocality_limit_one (y : Fin d → ℤ) :
    siteLimit (quasiInclusion d q) T y 1 = 0 := by
  have h' := ((ContinuousLinearMap.apply ℂ (QuasiLocal d q) (1 : QuasiLocal d q)).continuous.tendsto _).comp
    (hl.1 y)
  apply tendsto_nhds_unique h'
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({y} : Finset (Fin d → ℤ))] with W hW
  exact (quasiSite_one _ quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q)
    T hc hb (show y ∈ W from hW (Finset.mem_singleton_self _)) h1).symm

include hc hb hs h1 hl hi h in
theorem quasiFar_finite (A : LocalObs Y q) (hx : x ∈ D) :
    let I := quasiInclusion d q
    quasiFarEstimate (quasiSite I T D x) (e i) (regionToAmbient I Y A) := by
  intro I
  let B := latticeBall (i-1) x ∩ D
  have hB : x ∈ B := Finset.mem_inter.mpr ⟨center_in_ball _ _,hx⟩
  have hsep : Disjoint B Y := Disjoint.mono_left Finset.inter_subset_left
    (farBall_disjoint hi h)
  have herr : ‖quasiSite I T D x - quasiSite I T B x‖ ≤ e i := by
    refine hl.2.1 B D Finset.inter_subset_right x hB i hi ?_
    intro z hz
    obtain ⟨hzD,hzB⟩ := Finset.mem_sdiff.mp hz
    exact farBall_outside fun hz' => hzB (Finset.mem_inter.mpr ⟨hz',hzD⟩)
  have hd := quasiInclusion_dense d q
  exact far_oscillation_pair _ _ _ herr
    (quasiSite_one I quasiInclusion_norm quasiInclusion_comp hd T hc hb hx h1)
    (quasiSite_one I quasiInclusion_norm quasiInclusion_comp hd T hc hb hB h1) _
    (disjoint_quasiSite_zero I quasiInclusion_norm quasiInclusion_comp hd T hc hb hs h1 hB hsep A)

include hc hb hs h1 hl hi h in
theorem quasiFar_infinite (A : LocalObs Y q) :
    let I := quasiInclusion d q
    quasiFarEstimate (siteLimit I T x) (e i) (regionToAmbient I Y A) := by
  intro I
  let B := latticeBall (i-1) x
  have hB : x ∈ B := center_in_ball _ _
  have herr : ‖siteLimit I T x - quasiSite I T B x‖ ≤ e i :=
    hl.2.2 B x hB i hi (fun _ hz => farBall_outside hz)
  have hd := quasiInclusion_dense d q
  exact far_oscillation_pair _ _ _ herr (quasiSiteLocality_limit_one T hc hb h1 hl x)
    (quasiSite_one I quasiInclusion_norm quasiInclusion_comp hd T hc hb hB h1) _
    (disjoint_quasiSite_zero I quasiInclusion_norm quasiInclusion_comp hd T hc hb hs h1 hB
      (farBall_disjoint hi h) A)

include hc hb hs h1 hl in
theorem quasiSiteFar_of_locality : quasiSiteFar T e :=
  fun _ _ _ hi h A => ⟨fun _ => quasiFar_finite T hc hb hs h1 hl hi h A,
    quasiFar_infinite T hc hb hs h1 hl hi h A⟩

end StationaryStates.Common
