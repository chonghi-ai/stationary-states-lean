import StationaryStates.Common.UcpKmsDrift
import StationaryStates.Common.ThermalEmbedding

/-! A v5 §4. Transport of the shifted drift and an integrable
majorant for the mixed pair of jumps on a C*-algebra. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator

variable {E : Type} [CStarAlgebra E] {α : Type} [Fintype α]

def flowShiftK (β κ : ℝ) (τ : E → ℝ → E) (G : α → E) : E :=
  (∑ a, ∫ s, gaussianKernel s • (flowJump (-3*β) κ τ (G a) s *
    star (flowJump β κ τ (G a) s))) - star (flowK β κ τ G)

theorem flowShiftK_bound (β κ : ℝ) (hκ : 0 < κ) (τ : E → ℝ → E)
    (hn : ∀ A t, ‖τ A t‖ = ‖A‖) (B : E) (s : ℝ) :
    ‖flowJump (-3*β) κ τ B s * star (flowJump β κ τ B s)‖ ≤
      (kernelMass (fKernel (-3*β) κ) * ‖B‖) * (kernelMass (fKernel β κ) * ‖B‖) := by
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star]
  exact mul_le_mul (flowJump_norm _ κ hκ τ hn B s) (flowJump_norm β κ hκ τ hn B s)
    (norm_nonneg _) (mul_nonneg (kernelMass_nonneg _) (norm_nonneg _))

theorem flowShiftK_integrable (β κ : ℝ) (hκ : 0 < κ) (τ : E → ℝ → E)
    (hn : ∀ A t, ‖τ A t‖ = ‖A‖) (hc : ∀ A, Continuous (τ A)) (B : E) :
    Integrable (fun s => gaussianKernel s • (flowJump (-3*β) κ τ B s *
      star (flowJump β κ τ B s))) volume := by
  refine (gaussianKernel_integrable.norm.mul_const
    ((kernelMass (fKernel (-3*β) κ) * ‖B‖) * (kernelMass (fKernel β κ) * ‖B‖))).mono'
    (gaussianKernel_integrable.aestronglyMeasurable.smul ?_) ?_
  · exact ((hc _).mul (hc _).star).aestronglyMeasurable
  · exact Eventually.of_forall fun s => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (flowShiftK_bound β κ hκ τ hn B s) (norm_nonneg _)

variable {d q : ℕ} (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    {X D : Finset (Fin d → ℤ)} (β κ : ℝ) (hκ : 0 < κ)

include hcomp hΦ hκ in
theorem thermalShiftK_outer (h : X ⊆ D) (G : α → LocalObs D q) :
    regionToAmbient ι D (boxShiftK β κ (outerHam Φ h) G) =
      flowShiftK β κ (thermalFinite ι Φ X) (fun a => regionToAmbient ι D (G a)) := by
  simp only [boxShiftK, map_sub, map_sum, ← Matrix.star_eq_conjTranspose, map_star,
    thermalK_outer ι hcomp Φ hΦ β κ hκ h, flowShiftK]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro a _
  simp only [Matrix.star_eq_conjTranspose]
  rw [ambient_integral ι D _ (boxShiftK_integrable β κ hκ _
    (outerHam_hermitian Φ hΦ h) (G a))]
  simp only [map_smul, map_mul, ← Matrix.star_eq_conjTranspose, map_star,
    thermalJump_outer ι hcomp Φ hΦ β κ hκ h,
    thermalJump_outer ι hcomp Φ hΦ (-3*β) κ hκ h]

end StationaryStates.Common
