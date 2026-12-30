import StationaryStates.Common.ScaleLimit

/-! Conjunction of the comparison and all scales, with one weight and one dynamics. -/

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

def QuasiFlowScales (T : FiniteSystem d q) (P : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q)
    (M : ℝ) (e : ℕ → ℝ) : Prop :=
  let I := quasiInclusion d q
  QuasiDynamics T P ∧
  (∀ r N m : ℕ, 1 ≤ m → ∀ hN : r+2*m ≤ N,
    Summable (shellTailTerm d N m e) ∧
    ∀ A : LocalObs (latticeBox d r) q, ∀ t : ℝ, 0 ≤ t →
      ‖P t (I r A) - I N (fullTrajectory T A N (by omega) t)‖ ≤
        t * ‖A‖ * (comparisonD1 d N m r M t e + shellD2 d N m e)) ∧
  Tendsto (cutWindow d M) atTop atTop ∧
  (∀ N, 0 ≤ cutTheta d M e N) ∧
  (∀ p : ℝ, Tendsto (fun N : ℕ => (N : ℝ)^p * cutTheta d M e N) atTop (𝓝 0)) ∧
  (∀ r : ℕ, ∀ᶠ N : ℕ in atTop, ∃ hr : r ≤ N, ∀ A : LocalObs (latticeBox d r) q,
    ∀ t ∈ Set.Icc 0 (cutWindow d M N),
      ‖P t (I r A) - I N (fullTrajectory T A N hr t)‖ ≤ cutTheta d M e N * ‖A‖)

theorem scaleWindow_formula (d N : ℕ) (M : ℝ) :
    cutWindow d M N = (N : ℝ) / (4 * Real.exp 2 * M * 10^(d+1) * (Real.log (N : ℝ))^(2*d+2)) :=
  rfl

theorem scaleTheta_formula (d N : ℕ) (M : ℝ) (e : ℕ → ℝ) :
    let m := ⌈(Real.log (N : ℝ))^2⌉₊
    cutTheta d M e N = (N : ℝ) * (2 * (4 * (N : ℝ) + 1)^d *
      (e m + M * Real.exp (-((N : ℝ) / (8 * (Real.log (N : ℝ))^2)))) +
      (∑' j : ℕ, if m < j then 2 * (d : ℝ) * (2 * (N : ℝ) + 2 * j + 1)^(d-1) * e j else 0)) :=
  rfl

include hc hb hl hs h1 hg hd hq hM hmono he0 hK hct hdecay hp in
theorem quasiFlowScales_of_dynamics : QuasiFlowScales T P M e := by
  have hθ := cut_theta_decay d hd M hM K c hK hct e he0 hdecay
  refine ⟨hp, ?_, cutWindow_tendsto d M hM, fun n => ((hθ 0).1 n).2,
    fun p => (hθ p).2, quasiFlow_scales hc hb hl hs h1 hg hd hq hM hmono he0 K c hK hct hdecay hp⟩
  intro r N m hm hN
  exact ⟨shellTailTerm_summable d N m e he0 (decay_moment d K c hK hct e he0 hdecay),
    fun A _ ht => quasiFlow_comparison hc hb hl hs h1 hg hd hq hM hmono he0 K c hK hct
      hdecay hp hm hN A ht⟩

end StationaryStates.Common
