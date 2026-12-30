import StationaryStates.Common.UcpCriterionMidpoint

/-! B, Proposition 6.6 for the two actual samplers. One faithful reference
state works for every clock time, locality profile and admissible scale.
Only the chosen sampler needs to obey the given profile. -/
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (hF : ∀ x a, (F x a).IsHermitian)
    (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤) (h0 : Φ ∅ = 0)

def PrescribedScales (T : FiniteSystem d q) {ω : QuasiLocal d q →L[ℂ] ℂ}
    (hω : QuasiState ω) : Prop :=
  ∀ (e : ℕ → ℝ), Antitone e → (∀ j, 0 ≤ e j) →
    Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1)*e j else 0) →
    SystemLocality T e →
    ∀ L, ScaleCriterion d R (balanceVolume β Φ) e L →
    ∀ ν (hn : QuasiStationary T ν), MidpointCriterion T β Φ e R L hn.1 hω

include hβ hd hq hR hr htr hf hF hgen h0

set_option maxHeartbeats 1400000 in
theorem propositionB66_prescribed :
    ∃ ω : QuasiLocal d q →L[ℂ] ℂ, ∃ hω : QuasiState ω,
      EntireKMS β (thermalLimit (quasiInclusion d q) Φ) ω ∧
      (∀ Y : Finset (Fin d → ℤ),
        gibbsLowerWeight q Y.card β (originInteractionNorm Φ) • (1 : LocalObs Y q) ≤
          (hω.density Y).mat ∧ (hω.density Y).mat.PosDef) ∧
      PrescribedScales β Φ R (lindbladSystem q β κ hκ Φ hΦ F) hω ∧
      ∀ θ : ℝ, 0 < θ → PrescribedScales β Φ R (clockSystem q β κ hκ Φ hΦ F θ) hω := by
  obtain ⟨ω,hω,_,hk,hw⟩ := faithful_kms_exists β hβ.le Φ hΦ R hr hR htr
  refine ⟨ω,hω,hk,hw,?_,?_⟩
  · intro e hm he ht hl L hsc ν hn
    obtain ⟨hs,h1,hc⟩ := lindbladSystem_structural q β κ hκ Φ hΦ F
    have hb := (translated_system_bounds q hq β κ hκ Φ hΦ F hf 0 le_rfl).1
    have hg := (translated_generator_convergence β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf 0 le_rfl).1
    obtain ⟨_,_,hp,_⟩ := translated_dynamics β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf 0 le_rfl
    have hu := uniformBalance_of_locality _ β Φ e hd hr hβ.le hΦ htr h0 hs h1 hc hb hl he hm ht hg
      (nestedLogMonotone_lindblad β κ hκ Φ hΦ F hF) (fluxConstant_nonneg _ _ _)
      (mul_nonneg zero_le_two (mul_nonneg (kernelMass_nonneg _)
        (jumpBudget_nonneg _ _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))))
      (lindblad_layer_loss β κ hβ hκ Φ hΦ F hf hF)
    exact hu.midpoint_criterion _ β Φ hd hR hr hβ.le hΦ htr h0 he hc hb hp
      (lindblad_rate_bound β κ hβ hκ Φ hΦ F hf hF)
      (fun _ => translated_lindblad_iff_denseKMS β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen)
      hω hk (fun Y => (hw Y).1) hsc hn
  · intro θ hθ e hm he ht hl L hsc ν hn
    obtain ⟨hs,h1,hc⟩ := clockSystem_structural q β κ hκ Φ hΦ F θ
    have hb := (translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ.le).2
    have hg := (translated_generator_convergence β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ.le).2
    obtain ⟨_,_,_,hp⟩ := translated_dynamics β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ.le
    have hu := uniformBalance_of_locality _ β Φ e hd hr hβ.le hΦ htr h0 hs h1 hc hb hl he hm ht hg
      (nestedLogMonotone_clock β κ hκ Φ hΦ F hF θ hθ.le) (Real.sqrt_nonneg _) zero_le_one
      (clock_layer_loss β κ hβ hκ Φ hΦ F hF θ hθ.le)
    exact hu.midpoint_criterion _ β Φ hd hR hr hβ.le hΦ htr h0 he hc hb hp
      (clock_rate_bound β κ hβ hκ Φ hΦ F hF θ hθ.le)
      (fun _ => translated_clock_iff_denseKMS β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF hgen θ hθ h0)
      hω hk (fun Y => (hw Y).1) hsc hn

end StationaryStates.Common
