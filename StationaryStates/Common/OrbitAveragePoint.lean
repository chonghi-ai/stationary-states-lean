import StationaryStates.Common.OrbitShiftPair

/-! A Proposition 9.1. Average the local trace tests over the observation
box and dominate by the entropy production of the full working generator. -/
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

theorem trace_defect_transfer {w z : ℂ} {ε r : ℝ} (h : ‖w - z‖ ≤ ε) (hz : ‖z‖^2 ≤ r) :
    ‖w‖^2 ≤ 2 * r + 2 * ε^2 := by
  have hs := pow_le_pow_left₀ (norm_nonneg w)
    ((sub_le_iff_le_add'.mp ((norm_sub_norm_le w z).trans h))) 2
  nlinarith only [hs,hz,sq_nonneg (‖z‖ - ε)]

omit [NeZero q] in
theorem average_rate {n : ℕ} (hint : latticeBox d n ⊆ bulkInterior d (2*n))
    (σ : Density (Config (latticeBox d (2*n)) q)) (hσ : σ.mat.PosDef)
    (hdiss : BoxDissipation T γ) (f ε b : ℝ)
    (hz : ∀ x ∈ latticeBox d n, f ≤
      2 * b^2 * observableRate (T (latticeBox d (2*n)) (latticeBox d (2*n)) x) σ (γ (2*n)) +
        2 * ε^2) :
    (latticeBox d n).card * f ≤
      2 * b^2 * observableRate (interiorSum T (2*n)) σ (γ (2*n)) +
        (latticeBox d n).card * (2 * ε^2) := by
  let E := fun x => observableRate (T (latticeBox d (2*n)) (latticeBox d (2*n)) x)
    σ (γ (2*n))
  have hs : (∑ x ∈ latticeBox d n, E x) ≤ ∑ x ∈ bulkInterior d (2*n), E x :=
    Finset.sum_le_sum_of_subset_of_nonneg hint (fun x hx _ =>
      (hdiss (2*n) x (ambientInterior_sub d _ hx)).2 _ hσ)
  have ha := Finset.sum_le_sum hz
  rw [Finset.sum_const,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at ha
  rw [interiorSum,observableRate_sum]
  exact ha.trans (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) le_rfl)

include hc hb hl hs h1 he0 hg hq hd hM hK hct hdecay hP ht₀ ht hv hW

set_option maxHeartbeats 800000 in
theorem FiniteRateTest.average (hdiss : BoxDissipation T γ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let Y := latticeBox d (2*n)
      ∀ J (hj : IsTraceDual (interiorSum T (2*n)) J) s, s ∈ Set.Icc 0 t₀ →
        let ρ := volumeMix (hν.density Y) (γ (2*n)) n
        let σ := gkDensity hj (interiorSum_gk hg (2*n)) ρ s
        σ.mat.PosDef → (latticeBox d n).card * ‖ν (P s W)‖^2 ≤
          2 * b^2 * observableRate (interiorSum T (2*n)) σ (γ (2*n)) +
            (latticeBox d n).card * (2 * ε^2) := by
  have he : 0 < ε/3 := by positivity
  have hw : Tendsto volumeMixWeight atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hlim := (hw.const_mul 2).mul_const (‖W‖ + ε/3)
  rw [mul_zero,zero_mul] at hlim
  filter_upwards [halfBox_bulk d hd, hlim.eventually (ge_mem_nhds he), hW _ he,
    quasiFlow_shift_uniform hc hb hl hs h1 he0 hg hq hd hM K c hK hct hdecay hP ht₀ W he]
    with n hint hw' hu ha
  intro Y J hj s hs' ρ σ hσ
  refine average_rate hint σ hσ hdiss _ _ _ ?_
  intro x hx
  obtain ⟨B,hB,htest⟩ := hu x hx
  have hp := shift_pair_bound hc hb hg ht hν hv (γ (2*n)) hj x B hs'.1 hw' hB (ha x hx s hs')
  rw [show (3:ℝ)*(ε/3) = ε by ring] at hp
  rw [mul_assoc 2 (b^2)]
  exact trace_defect_transfer hp (htest σ hσ)

end StationaryStates.Common
