import StationaryStates.Common.UcpClockModel
import StationaryStates.Common.QuasiBoundary
import StationaryStates.Common.StepOperator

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
    (h0 : Φ ∅ = 0) (hF : ∀ x a, (F x a).IsHermitian)
    (x : Fin d → ℤ) (D : Finset (Fin d → ℤ)) (hx : x ∈ D)

include hq hf hθ hx in
theorem stepOperator_region_contract :
    ‖stepOperator (quasiSite (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) D x) θ‖ ≤ 1 := by
  rw [stepOperator, ← translated_clock_finite β κ hκ Φ hΦ F hq hf θ hθ D x hx, norm_smul,
    norm_inv, Complex.norm_ofNat]
  have hb := quasiSite_bound (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) (clockSystem q β κ hκ Φ hΦ F θ) (clockSystem_structural q β κ hκ Φ hΦ F θ).2.2 (clockSystem_bound_two q β κ hκ Φ hΦ F θ hθ) hx
  linarith

include hβ hq hR hr htr hf hθ in
theorem stepOperator_site_contract :
    ‖stepOperator (siteLimit (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) x) θ‖ ≤ 1 := by
  obtain ⟨_,_,_,_,_,hc⟩ := translated_boundary β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ
  rw [stepOperator, ← translated_clock_limit β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ x, norm_smul, norm_inv, Complex.norm_ofNat]
  have hb : ‖siteLimit (quasiInclusion d q) (clockSystem q β κ hκ Φ hΦ F θ) x‖ ≤ 2 := by
    apply le_of_tendsto (hc.1 x).norm
    filter_upwards [eventually_ge_atTop ({x} : Finset (Fin d → ℤ))] with Y hY
    exact quasiSite_bound (quasiInclusion d q) quasiInclusion_norm quasiInclusion_comp (quasiInclusion_dense d q) (clockSystem q β κ hκ Φ hΦ F θ) (clockSystem_structural q β κ hκ Φ hΦ F θ).2.2 (clockSystem_bound_two q β κ hκ Φ hΦ F θ hθ) (show x ∈ Y from hY (Finset.mem_singleton_self _))
  linarith

include hβ hq hR hr htr hf hθ in
theorem stepOperator_ball_diff {C c : ℝ}
    (hl : quasiSiteLocality (clockSystem q β κ hκ Φ hΦ F θ) (fun i => θ * decayProfile d C c i))
    (n : ℕ) (hn : 1 ≤ n) :
    ‖stepOperator (siteLimit (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) x) θ -
      stepOperator (quasiSite (quasiInclusion d q) (lindbladSystem q β κ hκ Φ hΦ F) (latticeBall n x) x) θ‖ ≤ θ/2 * decayProfile d C c n := by
  have hx' : x ∈ latticeBall n x := (mem_latticeBall n x x).mpr (by simp)
  have h := hl.2.2 (latticeBall n x) x hx' n hn (fun z hz =>
    (not_le.mp (mt (mem_latticeBall n x z).mpr hz)).le)
  rw [stepOperator,stepOperator,← translated_clock_limit β κ hβ hκ Φ hΦ F hq R hR hr htr hf θ hθ x,
    ← translated_clock_finite β κ hκ Φ hΦ F hq hf θ hθ _ x hx',
    ← smul_sub,norm_smul,norm_inv,Complex.norm_ofNat]
  linarith only [h]

end StationaryStates.Common
