import StationaryStates.Common.OrbitAverageFinite
import StationaryStates.Common.OrbitDefect

/-! A Proposition 9.1 for a general finite-rate test with the actual
Gibbs equilibrium boxes. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q]
    {T : FiniteSystem d q} (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M) {e : ℕ → ℝ} (hl : SystemLocality T e)
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (he0 : ∀ j, 0 ≤ e j)
    (hg : ∀ Y D x, GKForm (T Y D x))
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hM : 2 ≤ M)
    (K c : ℝ) (hK : 0 < K) (hct : 0 < c)
    (hdecay : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c*j))
    {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q} (hP : QuasiDynamics T P)
    {t₀ : ℝ} (ht₀ : 1 ≤ t₀)
    (ht : QuasiTranslation P) {ν : QuasiLocal d q →L[ℂ] ℂ}
    (hν : QuasiState ν) (hv : QuasiInvariant ν)
    {γ : BoxEquilibrium d q} {W : QuasiLocal d q} {b : ℝ}
    (hW : FiniteRateTest T γ W b)

variable (β : ℝ) (hβ : 0 ≤ β)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (R : ℕ) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)

include hc hb hl hs h1 he0 hg hq hd hM hK hct hdecay hP ht hν hv hβ hr htr

theorem FiniteRateTest.bound
    (hdiss : BoxDissipation T (gibbsBoxes β Φ hΦ))
    (hw : FiniteRateTest T (gibbsBoxes β Φ hΦ) W b) :
    QuasiTestBound P ν W (gibbsVolumeRate q β (originInteractionNorm Φ)) b := by
  apply quasiTestBound_of_finite hP
  intro t ht'
  let e := gibbsVolumeRate q β (originInteractionNorm Φ)
  have hlower (n : ℕ) : gibbsLowerWeight q (latticeBox d n).card β (originInteractionNorm Φ) •
      (1 : LocalObs (latticeBox d n) q) ≤ (gibbsBoxes β Φ hΦ n).mat := by
    have h := gibbsLocal_marginal β hβ Φ hΦ (originInteractionNorm_strength Φ hr htr)
      (Finset.Subset.refl (latticeBox d n))
    rwa [restrictState_self] at h
  have lim : Tendsto (fun ε : ℝ => 2^(d+1) * e * b^2 + 2 * ε^2 * t)
      (𝓝[>] 0) (𝓝 (2^(d+1) * e * b^2)) := by
    have h := (show Continuous (fun ε : ℝ => 2^(d+1) * e * b^2 + 2 * ε^2 * t)
      from by fun_prop).continuousWithinAt (x := 0) (s := Set.Ioi 0)
    simpa only [ContinuousWithinAt,zero_pow (by norm_num : 2 ≠ 0),mul_zero,zero_mul,add_zero] using h
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact FiniteRateTest.integral_approx hc hb hl hs h1 he0 hg hq hd hM K c hK hct hdecay
    hP ht' ht hν hv hw hdiss hβ (originInteractionNorm_nonneg Φ) hlower hε

end StationaryStates.Common
