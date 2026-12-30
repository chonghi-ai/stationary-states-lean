import StationaryStates.Common.ThermalIntegral

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory

variable {E : Type} [CStarAlgebra E]
variable {α : Type} [Fintype α] (β κ : ℝ)

def flowJump (τ : E → ℝ → E) (A : E) (s : ℝ) : E :=
  τ (flowFilter τ (fKernel β κ) A) s

def flowX (τ : E → ℝ → E) (G : α → E) : E :=
  ∑ a, star (flowJump β κ τ (G a) 0) * flowJump β κ τ (G a) 0

def flowK (τ : E → ℝ → E) (G : α → E) : E :=
  flowFilter τ (kKernel β) (flowX β κ τ G)

def flowSandwich (τ : E → ℝ → E) (B A : E) (s : ℝ) : E :=
  star (flowJump β κ τ B s) * A * flowJump β κ τ B s

def flowLindblad (τ : E → ℝ → E) (G : α → E) (A : E) : E :=
  (∑ a, ∫ s, gaussianKernel s • flowSandwich β κ τ (G a) A s) -
    star (flowK β κ τ G) * A - A * flowK β κ τ G

variable (hκ : 0 < κ) (τ : E → ℝ → E) (hn : ∀ A t, ‖τ A t‖ = ‖A‖)
    (hc : ∀ A, Continuous (τ A))

include hκ hn in
theorem flowJump_norm (B : E) (s : ℝ) :
    ‖flowJump β κ τ B s‖ ≤ kernelMass (fKernel β κ) * ‖B‖ := by
  rw [flowJump,hn]
  exact flowFilter_norm τ hn _ (fKernel_integrable β κ hκ) B

include hκ hn in
theorem flowSandwich_norm (B A : E) (s : ℝ) :
    ‖flowSandwich β κ τ B A s‖ ≤
      kernelMass (fKernel β κ) * ‖B‖ * ‖A‖ * (kernelMass (fKernel β κ) * ‖B‖) := by
  let L := flowJump β κ τ B s
  have h := flowJump_norm β κ hκ τ hn B s
  have hn' := kernelMass_nonneg (fKernel β κ)
  refine (norm_mul_le (star L * A) L).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) h
    (norm_nonneg _) (by positivity))
  rw [norm_star]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

include hc in
theorem flowSandwich_continuous (B A : E) : Continuous (flowSandwich β κ τ B A) :=
  ((hc _).star.mul continuous_const).mul (hc _)

include hκ hn hc in
theorem flowSandwich_integrable (B A : E) :
    Integrable (fun s => gaussianKernel s • flowSandwich β κ τ B A s) volume := by
  refine (gaussianKernel_integrable.norm.mul_const
    (kernelMass (fKernel β κ) * ‖B‖ * ‖A‖ * (kernelMass (fKernel β κ) * ‖B‖))).mono'
    (gaussianKernel_integrable.aestronglyMeasurable.smul
      (flowSandwich_continuous β κ τ hc B A).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun s => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (flowSandwich_norm β κ hκ τ hn B A s) (norm_nonneg _)

end StationaryStates.Common
