import StationaryStates.Common.DriftDelta
import StationaryStates.Common.LRMiddle

/-! The middle ball is used in both large volumes; its own X coefficient
is constructed inside that ball, prior to the common embedding. -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {α : Type} [Fintype α]
    (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)

variable {C μ v a : ℝ} (hq : 1 ≤ q) (hC : 0 < C)
    (hv : 0 < v) (ha : 0 < a) (haμ : a ≤ μ) (hl : FiniteLR Φ C μ v)
    {Y D D' : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (h : D ⊆ D') (g : D' ⊆ Y) (hx : x ∈ D)
    (i : ℕ) (hz : ∀ z ∈ D' \ D, (i : ℝ) ≤ dist z x)

variable (s₀ : ℝ) (hs : SiteSquareBound F s₀)
include hκ hΦ hq hC hv ha haμ hl hz hs
theorem finiteLR_drift (hi : 1 ≤ i) (hk : HasTilt (kKernel β) (a*v)) :
    let j : ℕ := i / 2
    let S := outerSpin F (g (h hx))
    ‖boxK β κ (outerHam Φ g) S - boxK β κ (outerHam Φ (h.trans g)) S‖ ≤
      2 * kernelMass (kKernel β) * (jumpCost β κ s₀ C v a * Real.exp (-a * j)) +
        driftCost β κ s₀ C v a * (1+(i:ℝ))^d * Real.exp (-a * j) := by
  intro j S
  let W := middleBall D x i
  obtain ⟨hW,hxW,hsize,hfar,hsep⟩ := middleBall_geometry h hx i hi hz
  have hfar' : ∀ z ∈ D \ W, (j:ℝ) ≤ dist z x := by
    intro z hz'
    obtain ⟨hD,hw⟩ := Finset.mem_sdiff.mp hz'
    exact hfar z (Finset.mem_sdiff.mpr ⟨h hD,hw⟩)
  exact drift_delta_le β κ _ _ (outerHam_hermitian Φ hΦ g)
    (outerHam_hermitian Φ hΦ (h.trans g)) S
    (boxX β κ (outerHam Φ ((hW.trans h).trans g)) S) _ _
    (finiteLR_X β κ hκ Φ hΦ F hq hC hv ha haμ hl (hW.trans h) g hxW j hfar s₀ hs)
    (finiteLR_X β κ hκ Φ hΦ F hq hC hv ha haμ hl hW (h.trans g) hxW j hfar' s₀ hs)
    (middle_average_delta β κ hκ Φ hΦ F hq hC hv ha haμ hl h g i s₀ hs hk hW hxW hsize j hsep)

end StationaryStates.Common
