import StationaryStates.Common.OrbitMeanCount

/-! Uniform zero upper Banach density for a single site test at the origin.
The center z is arbitrary and the chosen entropy bound is independent of z. -/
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

theorem upperBanachZero_of_count {E : Set (Fin d → ℤ)} {Θ : ℕ → ℝ} {C c : ℝ}
    (hΘ : Tendsto (fun i => Θ i / (latticeBox d i).card) atTop (𝓝 0))
    (hc : 0 < c)
    (hcount : ∀ᶠ n : ℕ in atTop, ∀ z, siteCount E n z * c ≤ C * Θ (2*n)) :
    UpperBanachZero E := by
  intro ε hε
  have hstep : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => show n ≤ 2*n by omega) tendsto_id
  have hlim := ((hΘ.comp hstep).const_mul C).mul_const ((2:ℝ)^d)
  rw [mul_zero,zero_mul] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < ε*c by positivity)),hcount]
    with n h hn z
  have hcard : 0 < ((latticeBox d (2*n)).card : ℝ) := by
    rw [latticeBox,card_latticeBall]
    positivity
  change C * (Θ (2*n) / (latticeBox d (2*n)).card) * 2^d < ε*c at h
  rw [← mul_div_assoc,div_mul_eq_mul_div] at h
  apply (mul_lt_mul_iff_left₀ hc).mp
  apply (mul_lt_mul_iff_left₀ (show (0:ℝ) < 2^d by positivity)).mp
  exact (mul_le_mul_of_nonneg_right (hn z) (by positivity)).trans_lt
    (((div_lt_iff₀ hcard).mp h).trans_le
      ((mul_le_mul_of_nonneg_left (halfBox_card d n) (by positivity)).trans_eq (by ring)))

variable (hβ : 0 ≤ β) {R : ℕ} (hr : InteractionRange Φ R)
    (htr : InteractionTranslates Φ) (h0 : Φ ∅ = 0)
    {b : ℝ} (hsmall : FiniteRateBound T β Φ b)
    (hω : QuasiState ω) (hw : QuasiSiteStationary T ω)
    (hlower : ∀ Y : Finset (Fin d → ℤ),
      gibbsLowerWeight q Y.card β (originInteractionNorm Φ) • (1 : LocalObs Y q) ≤
        (hω.density Y).mat)

include hp ht hc hb hcov hβ hr htr h0 hsmall hω hw hlower

theorem MeanDecay.origin (hm : MeanDecay T β Φ) (hn : QuasiStationary T ν)
    {r : ℕ} (A : LocalObs (latticeBox d r) q) {h : ℝ} (hh : 0 < h) :
    let ι := quasiInclusion d q
    UpperBanachZero (defectSet ν (siteLimit ι T 0 (ι r A)) h) := by
  intro ι
  obtain ⟨L,Θ,hΘ,hJ⟩ := hm
  have hw' (x : Fin d → ℤ) : ω (latticeShift ι x (siteLimit ι T 0 (ι r A))) = 0 := by
    rw [hp.site_shift hc hb hcov, hw]
  apply upperBanachZero_of_count (C := (b*‖A‖)^2) hΘ
    (show 0 < (h/4)^2 by positivity)
  filter_upwards [hp.siteApprox hc hb hcov A (show 0 < h/4 by positivity)] with n ha z
  let N := 2*n + L (2*n)
  have hN : 2*n ≤ N := Nat.le_add_right _ _
  have hz := hn.shifted hp ht z
  have hμ := hz.1.midpoint hω
  have hsize := entropySize_midpoint β Φ hz.1 hω hβ h0 (originInteractionNorm_nonneg Φ)
    (originInteractionNorm_strength Φ hr htr) hlower
  have hJ' := hJ _ hμ (hz.midpoint (hw.stationary hω hp)) hsize (2*n)
  have hσ := (hsize (latticeBox d N) ⟨_,center_in_ball _ _⟩).1
  exact (mean_count hsmall hN hh (ha N hN) hw' z hμ hσ).trans
    (mul_le_mul_of_nonneg_left hJ' (sq_nonneg _))

end StationaryStates.Common
