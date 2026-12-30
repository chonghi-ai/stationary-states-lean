import StationaryStates.Common.ScaleBridge
import StationaryStates.Common.OrbitDynamics

/-! Pass exterior comparisons through the actual infinite semigroup limit. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {d q r N m : ℕ} {T : FiniteSystem d q} (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M) {e : ℕ → ℝ} (hl : SystemLocality T e)
    (hs : SystemSupport T) (h1 : SystemKillsOne T) (hg : ∀ Y D x, GKForm (T Y D x))
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hM : 2 ≤ M) (hmono : Antitone e) (he0 : ∀ j, 0 ≤ e j)
    (K c : ℝ) (hK : 0 < K) (hct : 0 < c)
    (hdecay : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c*j))

variable [NeZero q] {P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q}
    (hp : QuasiDynamics T P)

include hc hb hp in
theorem quasiFlow_of_finite_bound {t b : ℝ} (ht : 0 ≤ t)
    (A : LocalObs (latticeBox d r) q) (hr : r ≤ N)
    (h : ∀ᶠ H : ℕ in atTop, ∃ hH : N ≤ H,
      ‖interiorTrajectory T A H (hr.trans hH) t -
        regionEmbed (latticeBox_mono hH) q (fullTrajectory T A N hr t)‖ ≤ b) :
    ‖P t (quasiInclusion d q r A) - quasiInclusion d q N (fullTrajectory T A N hr t)‖ ≤ b := by
  let I := quasiInclusion d q
  have ha := (hp.1 (I r A) t ht).tendsto_at (show t ∈ Set.Icc 0 t from ⟨ht,le_rfl⟩)
  apply le_of_tendsto (ha.sub (tendsto_const_nhds (x := I N (fullTrajectory T A N hr t)))).norm
  filter_upwards [h] with H hH
  obtain ⟨hH,hH'⟩ := hH
  change ‖ambientFlow I T H t (I r A) - I N (fullTrajectory T A N hr t)‖ ≤ b
  rw [ambientFlow_trajectory I quasiInclusion_norm quasiInclusion_comp
    (quasiInclusion_dense d q) T hc hb (hr.trans hH), ← quasiInclusion_comp hH, ← map_sub,
    quasiInclusion_norm]
  exact hH'

include hc hb hl hs h1 hg hd hq hM hmono he0 hK hct hdecay hp

theorem quasiFlow_comparison (hm : 1 ≤ m) (hN : r+2*m ≤ N)
    (A : LocalObs (latticeBox d r) q) {t : ℝ} (ht : 0 ≤ t) :
    ‖P t (quasiInclusion d q r A) -
        quasiInclusion d q N (fullTrajectory T A N (by omega) t)‖ ≤
      t * ‖A‖ * (comparisonD1 d N m r M t e + shellD2 d N m e) :=
  quasiFlow_of_finite_bound hc hb hp ht A (by omega)
    (interior_full_comparison hc hb hl hs h1 hg hd hq hM hmono he0 K c hK hct hdecay hm hN A ht)

theorem quasiFlow_scales (r : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ hr : r ≤ N, ∀ A : LocalObs (latticeBox d r) q,
      ∀ t ∈ Set.Icc 0 (cutWindow d M N),
      ‖P t (quasiInclusion d q r A) - quasiInclusion d q N (fullTrajectory T A N hr t)‖ ≤
        cutTheta d M e N * ‖A‖ := by
  filter_upwards [volume_comparison d q r hd hq M K c hM hK hct e hmono he0 hdecay] with N hN
  obtain ⟨hr,hN⟩ := hN
  refine ⟨hr,?_⟩
  intro A t ht
  apply quasiFlow_of_finite_bound hc hb hp ht.1 A hr
  filter_upwards [eventually_ge_atTop (2*N)] with H hH
  exact ⟨by omega, hN T hs h1 hb hc hl A H hH (system_gk_contracts hg _ _ _ _ _) t ht⟩

end StationaryStates.Common
