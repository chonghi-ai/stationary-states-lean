import StationaryStates.Common.ScaleStatement
import StationaryStates.Common.OrbitModel
import StationaryStates.Common.SiteLimitModels

/-! The comparison and its common scales for both samplers under the manuscript model data. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)

include hd hq hr hf hθ

set_option maxHeartbeats 1200000 in
theorem commuting_flow_scales (hcomm : InteractionCommutes Φ) :
    let M := samplerBound β κ (∑ a, ‖F 0 a‖^2)
    let e := cutoffWeight R M
    ∃ P Q : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q,
      QuasiFlowScales (lindbladSystem q β κ hκ Φ hΦ F) P M e ∧
      QuasiFlowScales (clockSystem q β κ hκ Φ hΦ F θ) Q M e := by
  intro M e
  obtain ⟨hmono,h0,_,hl,hw⟩ :=
    translated_commuting_locality β κ hκ Φ hΦ F hq R hr hcomm hf θ hθ
  obtain ⟨lb,cb⟩ := translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ
  obtain ⟨ls,l1,lc⟩ := lindbladSystem_structural q β κ hκ Φ hΦ F
  obtain ⟨cs,c1,cc⟩ := clockSystem_structural q β κ hκ Φ hΦ F θ
  have hoL : OrbitCauchy (lindbladSystem q β κ hκ Φ hΦ F) :=
    fun {r} => lindblad_commuting_uniform_cauchy d q r hd hq β κ _ R hκ Φ hΦ hr hcomm F hf.squareBound
  have hoC : OrbitCauchy (clockSystem q β κ hκ Φ hΦ F θ) :=
    fun {r} => clock_commuting_uniform_cauchy d q r hd hq β κ 0 R hκ Φ hΦ hr hcomm F θ hθ
  have hgL := lindbladSystem_gk q β κ hκ Φ hΦ F
  have hgC := clockSystem_gk q β κ hκ Φ hΦ F θ hθ
  have hM : 2 ≤ M := samplerBound_ge_two _ _ _
  have hM' : 0 < M := lt_of_lt_of_le (by norm_num) hM
  let K := 2*M*Real.exp R
  have hK : 0 < K := by unfold K; positivity
  have hdec := cutoffProfile_decay d R hM'.le
  have pl := quasiDynamics_of_system lc lb hl ls l1 h0 hoL hgL hq hd hM K 1 hK one_pos hdec
  have pc := quasiDynamics_of_system cc cb hw cs c1 h0 hoC hgC hq hd hM K 1 hK one_pos hdec
  exact ⟨_,_,
    quasiFlowScales_of_dynamics lc lb hl ls l1 hgL hd hq hM hmono h0 K 1 hK one_pos hdec pl,
    quasiFlowScales_of_dynamics cc cb hw cs c1 hgC hd hq hM hmono h0 K 1 hK one_pos hdec pc⟩

include hβ hR htr in
set_option maxHeartbeats 1200000 in
theorem translated_flow_scales :
    let M := samplerBound β κ (∑ a, ‖F 0 a‖^2)
    ∃ (e : ℕ → ℝ) (K c : ℝ), 0 < K ∧ 0 < c ∧ Antitone e ∧ (∀ j, 0 ≤ e j) ∧
      (∀ j, e j ≤ K * (1+(j:ℝ))^d * Real.exp (-c*j)) ∧
      Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1) * e j else 0) ∧
      ∃ P Q : ℝ → QuasiLocal d q →L[ℂ] QuasiLocal d q,
        QuasiFlowScales (lindbladSystem q β κ hκ Φ hΦ F) P M e ∧
        QuasiFlowScales (clockSystem q β κ hκ Φ hΦ F θ) Q M e := by
  intro M
  obtain ⟨e,K,c,hK,hc,hmono,h0,hdec,hs,hl,hw⟩ :=
    translated_finiteRange_locality β κ hκ Φ hΦ F hβ hq R hR hr htr hf θ hθ
  obtain ⟨lb,cb⟩ := translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ
  obtain ⟨ls,l1,lc⟩ := lindbladSystem_structural q β κ hκ Φ hΦ F
  obtain ⟨cs,c1,cc⟩ := clockSystem_structural q β κ hκ Φ hΦ F θ
  have hM : 2 ≤ M := samplerBound_ge_two _ _ _
  obtain ⟨P,Q,pl,pc⟩ := translated_dynamics β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ
  exact ⟨e,K,c,hK,hc,hmono,h0,hdec,hs,P,Q,
    quasiFlowScales_of_dynamics lc lb hl ls l1 (lindbladSystem_gk q β κ hκ Φ hΦ F)
      hd hq hM hmono h0 K c hK hc hdec pl,
    quasiFlowScales_of_dynamics cc cb hw cs c1 (clockSystem_gk q β κ hκ Φ hΦ F θ hθ)
      hd hq hM hmono h0 K c hK hc hdec pc⟩

end StationaryStates.Common
