import StationaryStates.Common.UcpBalanceAsymptotic
import StationaryStates.Common.OrbitBulkModel
import StationaryStates.Common.OrbitClockRate

/-! A Lemma 7.3 for both samplers with one common error sequence. -/
noncomputable section
namespace StationaryStates.Common
open Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator
variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (h0 : Φ ∅ = 0) (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hd : 1 ≤ d)
    (R : ℕ) (hR : 1 ≤ R) (hr : InteractionRange Φ R) (htr : InteractionTranslates Φ)
    (hf : SiteTranslates F) (hF : ∀ x a, (F x a).IsHermitian)
    (θ : ℝ) (hθ : 0 ≤ θ)

include hβ h0 hd hR hr htr hf hF hθ

theorem lemma73 :
    let M := samplerBound β κ (∑ a, ‖F 0 a‖^2)
    let Γ := gibbsBoxes β Φ hΦ
    let L := lindbladSystem q β κ hκ Φ hΦ F
    let C := clockSystem q β κ hκ Φ hΦ F θ
    ∃ e : ℕ → ℝ,
      let δ := bulkDelta d M 1 e
      let b := entropyAllowance d q β (originInteractionNorm Φ) δ
      QuasiBulk L 1 δ ∧ QuasiBulk C 1 δ ∧
      (b =O[atTop] (fun n : ℕ => (n:ℝ)^(d-1) * (Real.log n)^(2*d+3))) ∧
      ∀ᶠ n : ℕ in atTop, finiteEntropyBalance L Γ b n ∧ finiteEntropyBalance C Γ b n := by
  intro M Γ L C
  have hq := NeZero.pos q
  obtain ⟨e,_,_,_,_,_,_,_,hL,hC⟩ := translated_bulk β κ hβ hκ Φ hΦ F hd hq R hR hr htr
    hf θ hθ 1 le_rfl
  obtain ⟨lb,cb⟩ := translated_system_bounds q hq β κ hκ Φ hΦ F hf θ hθ
  have lc := (lindbladSystem_structural q β κ hκ Φ hΦ F).2.2
  have cc := (clockSystem_structural q β κ hκ Φ hΦ F θ).2.2
  have hS := originInteractionNorm_strength Φ hr htr
  have hS₀ := originInteractionNorm_nonneg Φ
  refine ⟨e,hL,hC,entropyAllowance_of_bulk hd hβ.le hS₀ hL,?_⟩
  exact (entropy_balance_bulk lc lb (lindbladSystem_gk q β κ hκ Φ hΦ F)
    β Φ hβ.le hΦ h0 hS hS₀ hL (lindblad_dissipation β κ hβ hκ Φ hΦ F hF)).and
    (entropy_balance_bulk cc cb (clockSystem_gk q β κ hκ Φ hΦ F θ hθ)
      β Φ hβ.le hΦ h0 hS hS₀ hC (clock_dissipation β κ hβ hκ Φ hΦ F hF θ hθ))

end StationaryStates.Common
