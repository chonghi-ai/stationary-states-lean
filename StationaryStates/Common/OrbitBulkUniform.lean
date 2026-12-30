import StationaryStates.Common.OrbitDynamics
import StationaryStates.Common.OrbitHalfBox

/-! The Duhamel comparison applies uniformly on a growing observation
box for every semigroup with the local derivatives of Proposition 2.4. -/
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

include hc hb hl hs h1 he0 hg hq hd hM hP

theorem quasiFlow_bulk_bound {n r : ℕ}
    (hsumm : Summable (fun j : ℕ => if 0 < j then (j : ℝ)^(d-1) * e j else 0))
    (hm : 1 ≤ logCutoff n) (hk : 1 ≤ bulkSteps d n)
    (hsize : r + 2 * logCutoff n * bulkSteps d n ≤ n)
    (A : LocalObs (latticeBox d r) q) {t : ℝ} (ht : t ∈ Set.Icc 0 t₀) :
    let ι := quasiInclusion d q
    ‖P t (ι r A) - ambientFlow ι T n t (ι r A)‖ ≤ bulkDelta d M t₀ e n * ‖A‖ * t := by
  intro ι
  obtain ⟨_,_,hz,ha,hcont,hu,_,hgen,_⟩ := hP
  have hp : ∀ s : ℝ, 0 ≤ s → ‖P s‖ ≤ 1 := fun _ h => (hu _ h).2.2
  have he := orbit_comparison_bound P hp hcont (ambientGenerator ι T n) (ι r A)
    (latticeGenerator ι T) (bulkDelta d M t₀ e n * ‖A‖) t ht.1
  rw [hz,ContinuousLinearMap.id_apply,one_mul] at he
  refine he ?_ (fun u hu' => orbit_bulk_bound ι quasiInclusion_norm quasiInclusion_comp
    (quasiInclusion_dense d q) T hc hb hl hs h1 he0 hg hq hd hM hsumm hm hk hsize A
    ⟨hu'.1,hu'.2.trans ht.2⟩)
  intro u hu'
  change HasDerivWithinAt (fun v => P v (ambientFlow ι T n (t-u) (ι r A)))
    (P u (latticeGenerator ι T (ambientFlow ι T n (t-u) (ι r A)))) (Set.Ici u) u
  rw [ambientFlow_trajectory ι quasiInclusion_norm quasiInclusion_comp
    (quasiInclusion_dense d q) T hc hb (show r ≤ n by omega),
    ← regionToAmbient_box ι quasiInclusion_comp n]
  exact orbit_semigroup_deriv P ha _ _ (hgen _ _).2.2 u hu'.1

include hK hct hdecay ht₀ in
theorem quasiFlow_bulk_uniform (R : ℕ) (b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let ι := quasiInclusion d q
    ∀ᶠ n : ℕ in atTop, ∀ A : LocalObs (latticeBox d (n+R)) q, ‖A‖ ≤ b →
      ∀ t ∈ Set.Icc 0 t₀,
      ‖P t (ι (n+R) A) - ambientFlow ι T (2*n) t (ι (n+R) A)‖ < ε := by
  intro ι
  have hstep : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => show n ≤ 2*n by omega) tendsto_id
  have hzero := ((orbit_delta_tendsto d hd M t₀ hM ht₀ K c hK hct e he0 hdecay).comp
    hstep).mul_const b
  rw [zero_mul] at hzero
  have hz := hzero.mul_const t₀
  rw [zero_mul] at hz
  filter_upwards [halfBox_depth d R hd,hz.eventually (gt_mem_nhds hε)] with n hn h A hA t ht
  have hδ := ((bulk_delta_decay d hd M t₀ hM ht₀ K c hK hct e he0 hdecay 0).1 (2*n)).2
  exact (quasiFlow_bulk_bound hc hb hl hs h1 he0 hg hq hd hM hP
    (decay_moment d K c hK hct e he0 hdecay) hn.1 hn.2.1 hn.2.2 A ht).trans_lt
    ((mul_le_mul (mul_le_mul_of_nonneg_left hA hδ) ht.2 ht.1
      (mul_nonneg hδ ((norm_nonneg _).trans hA))).trans_lt h)

end StationaryStates.Common
