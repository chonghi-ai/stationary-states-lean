import StationaryStates.Common.UcpLrFinite
import StationaryStates.Common.ThermalLR

/-! B v4 Proposition A.2. The finite and infinite alternatives are
statements about the actual Hamiltonian dynamics on the completion. -/
noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {d q R : ℕ} [NeZero q] {μ v C : ℝ}
    {Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q}

theorem FiniteLR0.thermalLR (hl : FiniteLR0 Φ C μ v) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hd : 1 ≤ d) (hC : 1 ≤ C) (hμ : 0 < μ) (hv : 0 < v)
    (hr : InteractionRange Φ R) (hR : 1 ≤ R) (htr : InteractionTranslates Φ) :
    fullLR Φ (lrC1 d R C μ v (originInteractionNorm Φ)) (μ/2) (2*v) := by
  intro X D hX i t A M
  have hq := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hJ := originInteractionNorm_nonneg Φ
  have hj := originInteractionNorm_strength Φ hr htr
  have hf (Y : Finset (Fin d → ℤ)) (h : D ⊆ Y)
      (hz : ∀ z ∈ Y \ D, ∀ y ∈ X, (i:ℝ) ≤ dist z y) :
      ‖localTau Φ (hX.trans h) t A - localTau Φ hX t A‖ ≤ M := by
    unfold localTau
    rw [← regionToAmbient_comp (quasiInclusion d q) quasiInclusion_comp h, ← map_sub,
      regionToAmbient_norm (quasiInclusion d q) quasiInclusion_norm hq, regionEmbed_evolution,
      regionEmbed_trans]
    exact hl.evolution hΦ hd hq hC hμ hv hr hj hJ hX h _ hz t A
  refine ⟨hf, fun hz => ?_⟩
  have ht := thermal_tendsto (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp
    (quasiInclusion_dense d q) Φ hΦ hq R hr hR _ hJ hj
    (regionToAmbient (quasiInclusion d q) X A) t
  refine le_of_tendsto (ht.sub (tendsto_const_nhds (x := localTau Φ hX t A))).norm ?_
  filter_upwards [eventually_ge_atTop D] with Y h
  rw [thermalFinite_local (quasiInclusion d q) quasiInclusion_comp Φ (hX.trans h)]
  exact hf Y h (fun z hz' => hz z (Finset.mem_sdiff.mp hz').2)

theorem thermalLR_zero (h : Φ = 0) (C μ v : ℝ) (hC : 0 ≤ C) : fullLR Φ C μ v := by
  have hH (D : Finset (Fin d → ℤ)) : boxHamiltonian D q Φ = 0 := by
    simp only [h, boxHamiltonian, Pi.zero_apply, map_zero, Finset.sum_const_zero]
  have he (D : Finset (Fin d → ℤ)) (A : QuasiLocal d q) (t : ℝ) :
      thermalFinite (quasiInclusion d q) Φ D A t = A := by
    simp only [thermalFinite, thermalPhase, hH, relativePhase, smul_zero,
      NormedSpace.exp_zero, map_one, one_mul, mul_one]
  intro X D hX i t A M
  have hm : 0 ≤ M := by unfold M; positivity
  constructor
  · intro Y hY _
    unfold localTau
    rw [← thermalFinite_local (quasiInclusion d q) quasiInclusion_comp Φ (hX.trans hY),
      ← thermalFinite_local (quasiInclusion d q) quasiInclusion_comp Φ hX, he, he, sub_self,
      norm_zero]
    exact hm
  · intro _
    unfold localTau thermalLimit
    rw [← thermalFinite_local (quasiInclusion d q) quasiInclusion_comp Φ hX]
    have hl : Tendsto (fun _ : Finset (Fin d → ℤ) => regionToAmbient (quasiInclusion d q) X A)
        atTop (𝓝 (regionToAmbient (quasiInclusion d q) X A)) := tendsto_const_nhds
    simpa only [he, hl.limUnder_eq, sub_self, norm_zero] using hm

theorem propositionA2 (hΦ : ∀ Z, (Φ Z).IsHermitian) (h0 : Φ ∅ = 0)
    (hd : 1 ≤ d) (hr : InteractionRange Φ R) (hR : 1 ≤ R) (htr : InteractionTranslates Φ)
    (hC : 1 ≤ C) (hμ : 0 < μ) (hv : 0 < v) (hl : FiniteLR0 Φ C μ v) :
    (Φ = 0 → ∀ c a w : ℝ, 0 < c → 0 < a → 0 < w → fullLR Φ c a w) ∧
    (Φ ≠ 0 →
      let C₃ := ∑' y : Fin d → ℤ, Real.exp (-(μ/2) * dist y 0)
      let C₁ := 2*C*C₃*((R:ℝ)+1)^d*Real.exp (μ*R)*originInteractionNorm Φ / (μ*v)
      0 < C₁ ∧ 0 < μ/2 ∧ 0 < 2*v ∧ fullLR Φ C₁ (μ/2) (2*v)) :=
  ⟨fun h c a w hc _ _ => thermalLR_zero h c a w hc.le, fun hn =>
    ⟨lrC1_pos R hd hC hμ hv (originInteractionNorm_pos h0 hr htr hn),
      half_pos hμ, mul_pos (by norm_num) hv, hl.thermalLR hΦ hd hC hμ hv hr hR htr⟩⟩

end StationaryStates.Common
