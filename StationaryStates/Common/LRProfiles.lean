import StationaryStates.Common.LRBoundary
import StationaryStates.Common.GaussTiltDrift

/-! B Lemma 3.3(b), using one supremum weight for both concrete systems. -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

def lrRate (μ v u : ℝ) : ℝ := min μ (u / (2*v))

theorem lrRate_pos {μ v u : ℝ} (hμ : 0 < μ) (hv : 0 < v) (hu : 0 < u) :
    0 < lrRate μ v u := lt_min hμ (by positivity)

theorem lrRate_mul_lt {μ v u : ℝ} (hv : 0 < v) (hu : 0 < u) :
    lrRate μ v u * v < u := by
  have h := (le_div_iff₀ (by positivity : 0 < 2*v)).mp
    (show lrRate μ v u ≤ u / (2*v) from min_le_right _ _)
  linarith

variable {d q : ℕ} {α : Type} [Fintype α]
    (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)

theorem lr_profiles (hq : 1 ≤ q) (s₀ : ℝ) (hs : SiteSquareBound F s₀)
    (C μ v U u : ℝ) (hC : 0 < C) (hμ : 0 < μ) (hv : 0 < v)
    (hU : 0 ≤ U) (hu : 0 < u) (hl : FiniteLR Φ C μ v)
    (hk : ∀ t : ℝ, ‖kKernel β t‖ ≤ U * Real.exp (-u * |t|)) (θ : ℝ) (hθ : 0 ≤ θ) :
    let a := lrRate μ v u
    let e := expEnvelope d (lrConstant β κ s₀ C v a) (a/2) θ
    SystemLocality (lindbladSystem q β κ hκ Φ hΦ F) e ∧
      SystemLocality (clockSystem q β κ hκ Φ hΦ F θ) e := by
  intro a e
  have ha : 0 < a := lrRate_pos hμ hv hu
  have haμ : a ≤ μ := min_le_left _ _
  have hm := kKernel_hasTilt β U u (a*v) hU (lrRate_mul_lt hv hu) hk
  have hp := lrConstant_pos β κ s₀ C v a hs.nonneg hC
  have hd := expEnvelope_dominates d _ (a/2) θ hp (by positivity) hθ
  constructor
  · intro Y D D' h g x hx i hi hz
    exact (finiteLR_boundary_pair β κ hκ Φ hΦ F hq hC hv ha haμ hl h g hx i hz s₀ hs hi hm θ hθ).1.trans (hd i).1
  · intro Y D D' h g x hx i hi hz
    exact (finiteLR_boundary_pair β κ hκ Φ hΦ F hq hC hv ha haμ hl h g hx i hz s₀ hs hi hm θ hθ).2.trans (hd i).2

end StationaryStates.Common
