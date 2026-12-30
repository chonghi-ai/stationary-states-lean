import StationaryStates.Common.OrbitLindbladLoss
import StationaryStates.Common.OrbitClockLoss

/-! B Corollary 6.3 on the observable side, uniform over all finite
regions and all sites. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d q : ℕ} [NeZero q] {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q) (hf : SiteTranslates F)
    (hF : ∀ x a, (F x a).IsHermitian) (θ : ℝ) (hθ : 0 ≤ θ)
    {D : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ D)
    (ρ : Density (Config D q)) (hρ : ρ.mat.PosDef)

def FiniteRateBound (T : FiniteSystem d q) (β : ℝ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ D x, x ∈ D → ∀ ρ : Density (Config D q), ρ.mat.PosDef →
    0 ≤ nestedEntropy T β Φ D ρ x ∧ ∀ B : LocalObs D q,
      ‖(ρ.mat * T D D x B).trace‖ ≤ b * Real.sqrt (nestedEntropy T β Φ D ρ x) * ‖B‖

theorem response_of_trace_norm {ι : Type} [Fintype ι] [DecidableEq ι]
    {L P : Obs ι →ₗ[ℂ] Obs ι} (h : IsTraceDual L P) (hg : GKForm L)
    (σ : Density ι) {a : ℝ} (ha : matrixTraceNorm (P σ.mat) ≤ a) (B : Obs ι) :
    ‖(σ.mat * L B).trace‖ ≤ a * ‖B‖ := by
  rw [← h]
  exact (matrixTraceNorm_pair _ (hg.predual_hermitian h σ) B).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

include hβ hF

include hf in
theorem lindblad_rate_bound :
    FiniteRateBound (lindbladSystem q β κ hκ Φ hΦ F) β Φ (2 * fluxConstant β κ (F 0)) := by
  refine ⟨mul_nonneg zero_le_two (fluxConstant_nonneg _ _ _),fun D x hx ρ hρ =>
    ⟨lindblad_nested_nonneg β κ hβ hκ Φ hΦ F hF hx ρ hρ,?_⟩⟩
  rw [site_lindblad_self β κ hκ Φ hΦ F hx]
  exact response_of_trace_norm (timeGen_dual _ _ _ _ _ _) (timeGen_gk _ _ _ _ _ _) ρ
    (lindblad_nested_small β κ hβ hκ Φ hΦ F hf hF hx ρ hρ)

include hθ in
theorem clock_rate_bound :
    FiniteRateBound (clockSystem q β κ hκ Φ hΦ F θ) β Φ (Real.sqrt 2) := by
  refine ⟨Real.sqrt_nonneg _,fun D x hx ρ hρ =>
    ⟨clock_nested_nonneg β κ hβ hκ Φ hΦ F hF θ hθ hx ρ hρ,?_⟩⟩
  have hg := clockSystem_gk q β κ hκ Φ hΦ F θ hθ D D x
  have hm := clock_nested_small β κ hβ hκ Φ hΦ F hF θ hθ hx ρ hρ
  rw [site_clock_self β κ hκ Φ hΦ F θ hx] at hg ⊢
  rw [Real.sqrt_mul zero_le_two] at hm
  exact response_of_trace_norm (clockDiff_dual _ _ _ _ _ _ _) hg ρ hm

end StationaryStates.Common
