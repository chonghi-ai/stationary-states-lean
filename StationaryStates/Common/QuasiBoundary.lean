import StationaryStates.Common.SiteLimitModels

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (θ : ℝ) (hθ : 0 ≤ θ)

theorem polynomial_tail_zero (d : ℕ) (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    Tendsto (decayProfile d C c) atTop (𝓝 0) := by
  have hn (i : ℕ) : 0 ≤ decayProfile d C c i := by unfold decayProfile; positivity
  exact siteWeight_tendsto d _ hn (decay_moment d C c hC hc _ hn (fun _ => le_rfl))

/- B Lemma 3.2. Retain θ even when it is below one or zero. Both
inequalities are operator-norm statements on the actual completion. -/
include hβ hq hR hr htr hf hθ in
theorem translated_boundary :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      quasiSiteLocality (lindbladSystem q β κ hκ Φ hΦ F) (decayProfile d C c) ∧
      quasiSiteLocality (clockSystem q β κ hκ Φ hΦ F θ) (fun i => θ * decayProfile d C c i) := by
  obtain ⟨S,hs,ht⟩ := exists_siteStrength_translate Φ hr htr.norm_eq
  let v := propagationSpeed d R S
  let C := 2 * Real.exp R
  let a := lrRate 1 v (driftRate β)
  let s₀ := ∑ l, ‖F 0 l‖^2
  let C' := lrConstant β κ s₀ C v a
  have hC : 0 < C := by unfold C; positivity
  have hv : 0 < v := propagationSpeed_pos d R S hs
  have hL : FiniteLR Φ C 1 v := finiteRange_LR Φ hΦ hq R hr hR S hs ht
  have hu := driftRate_pos hβ
  have ha : 0 < a := lrRate_pos zero_lt_one hv hu
  have ha' : a ≤ 1 := min_le_left _ _
  have hs₀ : SiteSquareBound F s₀ := hf.squareBound
  have hp : 0 < C' := lrConstant_pos β κ s₀ C v a hs₀.nonneg hC
  have hk := kKernel_hasTilt β (driftCap β) (driftRate β) (a*v)
    (by unfold driftCap; positivity) (lrRate_mul_lt hv hu) (kKernel_exponential_bound β hβ)
  have hz := polynomial_tail_zero d C' (a/2) hp (half_pos ha)
  obtain ⟨lb,cb⟩ := translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ
  refine ⟨C',a/2,hp,half_pos ha,?_,?_⟩
  · refine quasiSiteLocality_of_system _ (lindbladSystem_structural q β κ hκ Φ hΦ F).2.2 lb ?_ hz
    intro Y D D' h g x hx i hi hsep
    exact (finiteLR_boundary_pair β κ hκ Φ hΦ F hq hC hv ha ha' hL h g hx i hsep
      s₀ hs₀ hi hk θ hθ).1
  · have hzz := hz.const_mul θ
    rw [mul_zero] at hzz
    refine quasiSiteLocality_of_system _ (clockSystem_structural q β κ hκ Φ hΦ F θ).2.2 cb ?_ hzz
    intro Y D D' h g x hx i hi hsep
    exact (finiteLR_boundary_pair β κ hκ Φ hΦ F hq hC hv ha ha' hL h g hx i hsep
      s₀ hs₀ hi hk θ hθ).2

end StationaryStates.Common
