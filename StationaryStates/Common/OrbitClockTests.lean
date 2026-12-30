import StationaryStates.Common.OrbitDefect

/-! Clock tests only use the site at the origin. Their square-integrability
forces every cluster point to annihilate each individual site term.
Absolute convergence then gives stationarity. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} [NeZero q]
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    {ν ω : QuasiLocal d q →L[ℂ] ℂ}

def QuasiClockBound (T : FiniteSystem d q)
    (P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q)
    (ν : QuasiLocal d q →L[ℂ] ℂ) (e : ℝ) : Prop :=
  ∀ (Y : Finset (Fin d → ℤ)) (A : LocalObs Y q), QuasiTestBound P ν
    (siteLimit (quasiInclusion d q) T 0 (regionToAmbient (quasiInclusion d q) Y A))
    e (Real.sqrt 2 * ‖A‖)

def QuasiSiteStationary (T : FiniteSystem d q) (ω : QuasiLocal d q →L[ℂ] ℂ) : Prop :=
  ∀ x B, ω (siteLimit (quasiInclusion d q) T x B) = 0

variable {T : FiniteSystem d q} (hP : QuasiDynamics T P)
include hP

theorem QuasiSiteStationary.fixed (h : QuasiSiteStationary T ω) :
    ∀ t : ℝ, 0 ≤ t → ∀ B, ω (P t B) = ω B := by
  obtain ⟨_,_,_,_,_,_,_,hgen,hstat⟩ := hP
  apply (hstat ω).mp
  intro Y A
  rw [latticeGenerator, ω.map_tsum ((hgen Y A).1.of_norm)]
  simp only [h _ _, tsum_zero]

theorem QuasiCluster.clock_site (h : QuasiCluster P ν ω)
    (htr : QuasiTranslation P) (hν : QuasiInvariant ν)
    (hc : SystemCompatible T) {M : ℝ} (hm : SystemBound T M)
    {f : ℕ → ℝ} (hl : SystemLocality T f) (hf : Tendsto f atTop (𝓝 0))
    (hs : SystemShift T) {e : ℝ} (hb : QuasiClockBound T P ν e) :
    QuasiSiteStationary T ω := by
  let ι := quasiInclusion d q
  refine h.zero_translated hP htr hν (fun x => siteLimit ι T x)
    (siteLimit ι T 0).continuous ?_ e (fun u => Real.sqrt 2 * u) hb
  intro x A
  simpa only [zero_add] using siteLimit_shift ι quasiInclusion_norm quasiInclusion_comp
    (quasiInclusion_dense d q) T hc hm hl hf hs x 0 A

end StationaryStates.Common
