import StationaryStates.Common.LRProfiles
import StationaryStates.Common.KContourBound

/-! For β > 0 the kernel estimate in A L373–375 supplies the remaining scalar input. -/
noncomputable section
namespace StationaryStates.Common

def driftCap (β : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (Real.pi ^ 2 / (2 * β ^ 2))

def driftRate (β : ℝ) : ℝ := Real.pi / β

theorem driftRate_pos {β : ℝ} (hβ : 0 < β) : 0 < driftRate β :=
  div_pos Real.pi_pos hβ

theorem lr_positive_profiles {d q : ℕ} {α : Type} [Fintype α]
    (β κ : ℝ) (hβ : 0 < β) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)
    (hq : 1 ≤ q) (s₀ : ℝ) (hs : SiteSquareBound F s₀)
    (C μ v : ℝ) (hC : 0 < C) (hμ : 0 < μ) (hv : 0 < v) (hl : FiniteLR Φ C μ v)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    let a := lrRate μ v (driftRate β)
    let e := expEnvelope d (lrConstant β κ s₀ C v a) (a/2) θ
    SystemLocality (lindbladSystem q β κ hκ Φ hΦ F) e ∧
      SystemLocality (clockSystem q β κ hκ Φ hΦ F θ) e := by
  have hcap : 0 ≤ driftCap β := by unfold driftCap; positivity
  exact lr_profiles β κ hκ Φ hΦ F hq s₀ hs C μ v (driftCap β) (driftRate β)
    hC hμ hv hcap (driftRate_pos hβ) hl (kKernel_exponential_bound β hβ) θ hθ

end StationaryStates.Common
