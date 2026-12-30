import StationaryStates.Common.DpiNested
import StationaryStates.Common.OrbitDecayKMS
import StationaryStates.Common.BalanceUniform

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F)

    (hF : ∀ x a, (F x a).IsHermitian)
    (hgen : ∀ x, Algebra.adjoin ℂ (Set.range (F x)) = ⊤)
    (h0 : Φ ∅ = 0) (θ : ℝ) (hθ : 0 < θ)
    {e : ℕ → ℝ} (hm : Antitone e) (he : ∀ j, 0 ≤ e j)
    (ht : Summable (fun j : ℕ => if 0 < j then (j:ℝ)^(d-1)*e j else 0))
    (hL : SystemLocality (lindbladSystem q β κ hκ Φ hΦ F) e) (hC : SystemLocality (clockSystem q β κ hκ Φ hΦ F θ) e)

include hβ hd hq hR hr htr hf hF h0 hθ hm he ht hL hC in
theorem translated_balance :
    UniformBalance (lindbladSystem q β κ hκ Φ hΦ F) β Φ e R (fluxConstant β κ (F 0)) (2 * (kernelMass (kKernel β) * jumpBudget β κ (∑ a, ‖F 0 a‖^2))) ∧
    UniformBalance (clockSystem q β κ hκ Φ hΦ F θ) β Φ e R (Real.sqrt 2) 1 := by
  obtain ⟨hb,hbc⟩ := translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ.le
  obtain ⟨hg,hgc⟩ := translated_generator_convergence β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf θ hθ.le
  obtain ⟨hs,h1,hc⟩ := lindbladSystem_structural q β κ hκ Φ hΦ F
  obtain ⟨hu,h2,hv⟩ := clockSystem_structural q β κ hκ Φ hΦ F θ
  exact ⟨uniformBalance_of_locality _ β Φ e hd hr hβ.le hΦ htr h0 hs h1 hc hb hL he hm ht hg
    (nestedLogMonotone_lindblad β κ hκ Φ hΦ F hF) (fluxConstant_nonneg _ _ _)
    (mul_nonneg zero_le_two (mul_nonneg (kernelMass_nonneg _)
      (jumpBudget_nonneg _ _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))))
    (lindblad_layer_loss β κ hβ hκ Φ hΦ F hf hF),
    uniformBalance_of_locality _ β Φ e hd hr hβ.le hΦ htr h0 hu h2 hv hbc hC he hm ht hgc
      (nestedLogMonotone_clock β κ hκ Φ hΦ F hF θ hθ.le) (Real.sqrt_nonneg _) zero_le_one
      (clock_layer_loss β κ hβ hκ Φ hΦ F hF θ hθ.le)⟩

include hβ hd hq hR hr htr hf hF h0 hθ hm he ht hL hC in
theorem translated_scale_decay {L : ℕ → ℕ} (hsc : ScaleCriterion d R (balanceVolume β Φ) e L) :
    NestedDecay (lindbladSystem q β κ hκ Φ hΦ F) β Φ ∧ NestedDecay (clockSystem q β κ hκ Φ hΦ F θ) β Φ := by
  obtain ⟨hu,hv⟩ := translated_balance β κ hβ hκ Φ hΦ F hd hq R hR hr htr hf hF h0 θ hθ hm he ht hL hC
  exact ⟨hu.decay _ β Φ e hd hR hβ.le he (lindblad_rate_bound β κ hβ hκ Φ hΦ F hf hF) hsc,
    hv.decay _ β Φ e hd hR hβ.le he (clock_rate_bound β κ hβ hκ Φ hΦ F hF θ hθ.le) hsc⟩

end StationaryStates.Common
