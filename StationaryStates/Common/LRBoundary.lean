import StationaryStates.Common.LRDrift
import StationaryStates.Common.HalfScaleDecay
import StationaryStates.Common.DuhamelClockLocal

/-! B Lemma 3.2 in any finite outer volume. The rate a is freely chosen
below the Lieb–Robinson exponent, subject to the drift moment constraint. -/

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

def lrConstant (β κ s₀ C v a : ℝ) : ℝ :=
  localityConstant (jumpCost β κ s₀ C v a) (tiltedMass gaussianKernel (a*v))
    (kernelMass (kKernel β)) (driftCost β κ s₀ C v a) a

theorem lrConstant_pos (β κ s₀ C v a : ℝ) (hs : 0 ≤ s₀) (hC : 0 < C) :
    0 < lrConstant β κ s₀ C v a :=
  localityConstant_pos (jumpCost_nonneg _ _ _ _ _ _ hs hC)
    (tiltedMass_nonneg _ _) (kernelMass_nonneg _) (driftCost_nonneg _ _ _ _ _ _ hs hC)

variable {d q : ℕ} {α : Type} [Fintype α]
    (β κ : ℝ) (hκ : 0 < κ)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (F : (x : Fin d → ℤ) → α → LocalObs {x} q)

theorem system_expanded {Y D : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (h : D ⊆ Y) (hx : x ∈ D) :
    lindbladSystem q β κ hκ Φ hΦ F Y D x =
      timeGen β κ hκ (outerHam Φ h) (outerHam_hermitian Φ hΦ h) (outerSpin F (h hx)) := by
  rw [lindbladSystem_valid _ _ _ _ _ _ _ h hx]
  ext A : 1
  simp only [outerSiteGen, timeGen_apply, regionEmbed_trans, outerSpin, outerHam]
  rfl


variable {C μ v a : ℝ} (hq : 1 ≤ q) (hC : 0 < C)
    (hv : 0 < v) (ha : 0 < a) (haμ : a ≤ μ) (hl : FiniteLR Φ C μ v)
    {Y D D' : Finset (Fin d → ℤ)} {x : Fin d → ℤ}
    (h : D ⊆ D') (g : D' ⊆ Y) (hx : x ∈ D)
    (i : ℕ) (hz : ∀ z ∈ D' \ D, (i : ℝ) ≤ dist z x)

variable (s₀ : ℝ) (hs : SiteSquareBound F s₀)
include hκ hΦ hq hC hv ha haμ hl h g hx hz hs

theorem finiteLR_lindblad (hi : 1 ≤ i) (hk : HasTilt (kKernel β) (a*v)) :
    let T := lindbladSystem q β κ hκ Φ hΦ F
    ‖(T Y D' x - T Y D x).toContinuousLinearMap‖ ≤
      decayProfile d (lrConstant β κ s₀ C v a) (a/2) i := by
  dsimp only
  rw [system_expanded β κ hκ Φ hΦ F g (h hx),
    system_expanded β κ hκ Φ hΦ F (h.trans g) hx]
  have hK := finiteLR_drift β κ hκ Φ hΦ F hq hC hv ha haμ hl h g hx i hz s₀ hs hi hk
  have raw := timeGen_delta_le β κ hκ _ _ (outerHam_hermitian Φ hΦ g)
    (outerHam_hermitian Φ hΦ (h.trans g)) (outerSpin F (g (h hx))) s₀
    (outerSpin_square F hq s₀ hs (g (h hx))) _ (a*v) (jumpFactor_nonneg β κ C v a i hC)
    (finiteLR_jump β κ hκ Φ hΦ F hq hC hv ha haμ hl h g hx i hz) (gaussianKernel_hasTilt _) _
    ((norm_nonneg _).trans hK) hK
  rw [jumpFactor_cost] at raw
  exact raw.trans (halfScale_decay d i (jumpCost_nonneg _ _ _ _ _ _ hs.nonneg hC)
    (tiltedMass_nonneg _ _) (kernelMass_nonneg _) (driftCost_nonneg _ _ _ _ _ _ hs.nonneg hC) ha)

theorem finiteLR_boundary_pair (hi : 1 ≤ i) (hk : HasTilt (kKernel β) (a*v))
    (θ : ℝ) (hθ : 0 ≤ θ) :
    let T := lindbladSystem q β κ hκ Φ hΦ F
    let E := clockSystem q β κ hκ Φ hΦ F θ
    let b := decayProfile d (lrConstant β κ s₀ C v a) (a/2) i
    ‖(T Y D' x - T Y D x).toContinuousLinearMap‖ ≤ b ∧
      ‖(E Y D' x - E Y D x).toContinuousLinearMap‖ ≤ θ*b := by
  have hL := finiteLR_lindblad β κ hκ Φ hΦ F hq hC hv ha haμ hl h g hx i hz s₀ hs hi hk
  exact ⟨hL, (clock_difference_local β κ hκ Φ hΦ F θ hθ h g hx).trans
    (mul_le_mul_of_nonneg_left hL hθ)⟩

end StationaryStates.Common
