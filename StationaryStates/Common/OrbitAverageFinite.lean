import StationaryStates.Common.OrbitAveragePoint
import StationaryStates.Common.OrbitBalance
import StationaryStates.Common.PinskerBound
import StationaryStates.Common.RelativeUpper

/-! A Proposition 9.1 on each finite time interval. The volume ratio is
bounded by 2^d at every radius. The offset on the right can be made
arbitrarily small by increasing the volume. -/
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

variable (hdiss : BoxDissipation T γ) {β S : ℝ} (hβ : 0 ≤ β) (hS : 0 ≤ S)
    (hγ : ∀ n, gibbsLowerWeight q (latticeBox d n).card β S •
      (1 : LocalObs (latticeBox d n) q) ≤ (γ n).mat)

include hc hb hl hs h1 he0 hg hq hd hM hK hct hdecay hP ht₀ ht hν hv hW hdiss hβ hS hγ

set_option maxHeartbeats 900000 in
theorem FiniteRateTest.integral_approx {ε : ℝ} (hε : 0 < ε) :
    (∫ t in (0 : ℝ)..t₀, ‖ν (P t W)‖^2) ≤
      2^(d+1) * gibbsVolumeRate q β S * b^2 + 2 * ε^2 * t₀ := by
  obtain ⟨n,hn⟩ := (FiniteRateTest.average hc hb hl hs h1 he0 hg hq hd hM
    K c hK hct hdecay hP ht₀ ht hν hv hW hdiss hε).exists
  let N := 2*n
  let Y := latticeBox d N
  let ρ := volumeMix (hν.density Y) (γ N) n
  have hγ' := posDef_of_positive_scalar_lower (gibbsLowerWeight_pos _ _ _) (hγ N)
  have hρ : ρ.mat.PosDef := volumeMix_faithful _ _ hγ' n
  obtain ⟨J,hj,hj0⟩ := traceDual_sum_exists (γ N) (bulkInterior d N) (T Y Y)
    (fun x hx => (hdiss N x (ambientInterior_sub d N hx)).1)
  let σ := gkDensity hj (interiorSum_gk hg N) ρ
  have hp (t : ℝ) (ht' : 0 ≤ t) : (σ t).mat.PosDef :=
    gkDensity_posDef hj (interiorSum_gk hg N) ρ (γ N) hρ hγ' hj0 ht'
  let D := fun t => relativeEntropy (σ t) (γ N)
  let E := fun t => observableRate (interiorSum T N) (σ t) (γ N)
  have ht' : 0 ≤ t₀ := zero_le_one.trans ht₀
  have h₀ : D 0 ≤ (Y.card : ℝ) * gibbsVolumeRate q β S :=
    relativeEntropy_le (σ 0) _ _ _ hβ hS (hp 0 le_rfl) (hγ N)
  have h₁ : 0 ≤ D t₀ := relativeEntropy_nonneg (σ t₀) _ (hp _ ht') hγ'
  have hm : 0 < ((latticeBox d n).card : ℝ) := by
    rw [latticeBox,card_latticeBall]
    positivity
  refine integrated_cost (D := D) (E := E) ht'
    ((quasiFlow_test_uniform hP ν W).continuousOn.norm.pow 2) hm (halfBox_card d n)
    (gibbsVolumeRate_nonneg hβ hS) h₀ h₁ ?_ ?_
  · intro t h
    exact gkDensity_entropy_deriv hj (interiorSum_gk hg N) ρ (γ N) hρ hγ' hj0 h.1
  · intro t h
    exact hn J hj t h (hp t h.1)

end StationaryStates.Common
