import StationaryStates.Common.OrbitRateTest
import StationaryStates.Common.OrbitDensity

/-! Moving trace tests for the actual finite trajectory. The Gibbs weight
can be chosen as exp(-n), since no logarithm estimate on the input is
needed in the time-integrated argument. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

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

def interiorSum (T : FiniteSystem d q) (N : ℕ) :
    LocalObs (latticeBox d N) q →ₗ[ℂ] LocalObs (latticeBox d N) q :=
  ∑ x ∈ bulkInterior d N, T (latticeBox d N) (latticeBox d N) x

include hg in
omit [NeZero q] in
theorem interiorSum_gk (N : ℕ) : GKForm (interiorSum T N) :=
  gkForm_sum _ _ (fun x _ => hg _ _ x)

include hc hb hg ht hv in
theorem shift_pair_bound {N n : ℕ} (γ : Density (Config (latticeBox d N) q))
    {J : LocalObs (latticeBox d N) q →ₗ[ℂ] LocalObs (latticeBox d N) q}
    (hj : IsTraceDual (interiorSum T N) J) (x : Fin d → ℤ) (B : LocalObs (latticeBox d N) q)
    {s ε : ℝ} (hs' : 0 ≤ s)
    (hsize : 2 * volumeMixWeight n * (‖W‖ + ε) ≤ ε)
    (hB : ‖quasiInclusion d q N B - latticeShift (quasiInclusion d q) x W‖ < ε)
    (ha : ‖P s (latticeShift (quasiInclusion d q) x W) -
      ambientFlow (quasiInclusion d q) T N s (latticeShift (quasiInclusion d q) x W)‖ < ε) :
    let ρ := hν.density (latticeBox d N)
    let σ := gkDensity hj (interiorSum_gk hg N) (volumeMix ρ γ n) s
    ‖ν (P s W) - (σ.mat * B).trace‖ ≤ 3 * ε := by
  intro ρ σ
  let ι := quasiInclusion d q
  let X := latticeShift ι x W
  let F := ambientFlow ι T N s
  have hnorm : ‖B‖ ≤ ‖W‖ + ε := by
    rw [← quasiInclusion_norm N B]
    have hX : ‖X‖ = ‖W‖ :=
      latticeShift_norm ι quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) x W
    linarith only [norm_sub_norm_le (ι N B) X,hB,hX]
  have hm : dist ((σ.mat * B).trace) (ν (F (ι N B))) ≤ ε := by
    have h := (gkDensity_mix_diff hj (interiorSum_gk hg N) ρ γ n hs' B).trans
      ((mul_le_mul_of_nonneg_left hnorm
        (mul_nonneg (by norm_num) (volumeMix_pos n).le)).trans hsize)
    rw [dist_eq_norm,ambientFlow_apply ι quasiInclusion_norm quasiInclusion_comp
      (quasiInclusion_dense d q) T hc hb (le_refl N),← regionToAmbient_box ι
      quasiInclusion_comp N,← hν.density_pair]
    exact h
  have hu : dist (ν (F (ι N B))) (ν (F X)) ≤ ε := by
    have hc' : ‖F‖ ≤ 1 := (ambientFlow_ucp ι quasiInclusion_norm quasiInclusion_comp
      (quasiInclusion_dense d q) T hc hb hg N hs').2.2
    rw [dist_eq_norm,← map_sub,← map_sub]
    exact (hν.apply_le _).trans ((F.le_of_opNorm_le hc' _).trans
      ((one_mul _).le.trans hB.le))
  have hw : dist (ν (F X)) (ν (P s W)) ≤ ε := by
    rw [dist_comm,← ht.2 ν hv s hs' x W,dist_eq_norm,← map_sub]
    exact (hν.apply_le _).trans ha.le
  rw [← dist_eq_norm,dist_comm]
  exact (dist_triangle _ (ν (F (ι N B))) _).trans
    ((add_le_add hm ((dist_triangle _ (ν (F X)) _).trans (add_le_add hu hw))).trans_eq (by ring))

end StationaryStates.Common
