import StationaryStates.Common.ThermalCoefficients

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory Matrix
variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hq : 1 ≤ q) {X D D' : Finset (Fin d → ℤ)}
    (β κ : ℝ) (hκ : 0 < κ) {α : Type} [Fintype α]

theorem ambient_integral (D : Finset (Fin d → ℤ)) (g : ℝ → LocalObs D q)
    (hg : open scoped Matrix.Norms.Elementwise in Integrable g volume) :
    regionToAmbient ι D (@integral ℝ (LocalObs D q) Matrix.normedAddCommGroup Matrix.normedSpace
      _ volume g) = ∫ t, regionToAmbient ι D (g t) := by
  rw [obs_integral_eq_l2]
  exact ((regionToAmbient ι D).toAlgHom.toLinearMap.toContinuousLinearMap.integral_comp_comm
    (obs_l2_integrable hg)).symm

include hcomp in
theorem thermalFinite_outer (h : X ⊆ D) (A : LocalObs D q) (t : ℝ) :
    thermalFinite ι Φ X (regionToAmbient ι D A) t =
      regionToAmbient ι D (boxEvolution (outerHam Φ h) t A) := by
  have hp (s : ℝ) : thermalPhase ι Φ X s =
      regionToAmbient ι D (relativePhase (outerHam Φ h) s) := by
    rw [thermalPhase, ← regionToAmbient_comp ι hcomp h, relativePhase_eq, relativePhase_eq,
      regionEmbed_exp, map_smul]
    rfl
  rw [thermalFinite,hp,hp,relativePhase_evolution,map_mul,map_mul]

include hcomp hΦ in
theorem thermalFilter_outer (h : X ⊆ D) (φ : ℝ → ℂ) (hφ : Integrable φ volume)
    (A : LocalObs D q) :
    regionToAmbient ι D (boxAverage (outerHam Φ h) φ A) =
      flowFilter (thermalFinite ι Φ X) φ (regionToAmbient ι D A) := by
  unfold boxAverage flowFilter
  rw [ambient_integral ι D _ (boxEvolution_weighted_integrable _
    (outerHam_hermitian Φ hΦ h) φ hφ A)]
  simp only [map_smul, thermalFinite_outer ι hcomp Φ h]

include hcomp hΦ hκ

theorem thermalJump_outer (h : X ⊆ D) (A : LocalObs D q) (s : ℝ) :
    regionToAmbient ι D (boxJump β κ s (outerHam Φ h) A) =
      flowJump β κ (thermalFinite ι Φ X) (regionToAmbient ι D A) s := by
  rw [boxJump, ← thermalFinite_outer ι hcomp Φ h, thermalFilter_outer ι hcomp Φ hΦ h _ (fKernel_integrable β κ hκ)]
  rfl

theorem thermalX_outer (h : X ⊆ D) (G : α → LocalObs D q) :
    regionToAmbient ι D (boxX β κ (outerHam Φ h) G) =
      flowX β κ (thermalFinite ι Φ X) (fun a => regionToAmbient ι D (G a)) := by
  simp only [boxX, map_sum, map_mul, ← Matrix.star_eq_conjTranspose, map_star,
    thermalJump_outer ι hcomp Φ hΦ β κ hκ h, flowX]

theorem thermalK_outer (h : X ⊆ D) (G : α → LocalObs D q) :
    regionToAmbient ι D (boxK β κ (outerHam Φ h) G) =
      flowK β κ (thermalFinite ι Φ X) (fun a => regionToAmbient ι D (G a)) := by
  rw [boxK, thermalFilter_outer ι hcomp Φ hΦ h _ (kKernel_integrable β), thermalX_outer ι hcomp Φ hΦ β κ hκ h]
  rfl

theorem thermalLindblad_outer (h : X ⊆ D) (G : α → LocalObs D q) (A : LocalObs D q) :
    regionToAmbient ι D (timeGen β κ hκ (outerHam Φ h)
      (outerHam_hermitian Φ hΦ h) G A) =
      flowLindblad β κ (thermalFinite ι Φ X)
        (fun a => regionToAmbient ι D (G a)) (regionToAmbient ι D A) := by
  simp only [timeGen_apply, map_sub, map_sum, map_mul, ← Matrix.star_eq_conjTranspose, map_star,
    thermalK_outer ι hcomp Φ hΦ β κ hκ h, flowLindblad]
  congr 2
  refine Finset.sum_congr rfl ?_
  intro a _
  simp only [Matrix.star_eq_conjTranspose]
  rw [ambient_integral ι D _ (boxJump_obs_integrable β κ hκ _
    (outerHam_hermitian Φ hΦ h) (G a) A)]
  simp only [flowSandwich, map_smul, map_mul, ← Matrix.star_eq_conjTranspose, map_star,
    thermalJump_outer ι hcomp Φ hΦ β κ hκ h]

end StationaryStates.Common
