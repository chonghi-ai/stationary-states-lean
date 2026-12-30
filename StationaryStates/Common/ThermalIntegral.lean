import StationaryStates.Common.ThermalGroup

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open MeasureTheory

variable {E : Type} [CStarAlgebra E]

def flowFilter (τ : E → ℝ → E) (φ : ℝ → ℂ) (A : E) : E :=
  ∫ t, φ t • τ A t

theorem flowFilter_integrable (τ : E → ℝ → E)
    (hn : ∀ A t, ‖τ A t‖ = ‖A‖) (hc : ∀ A, Continuous (τ A))
    (φ : ℝ → ℂ) (hφ : Integrable φ volume) (A : E) :
    Integrable (fun t => φ t • τ A t) volume := by
  apply (hφ.norm.mul_const ‖A‖).mono'
    (hφ.aestronglyMeasurable.smul (hc A).aestronglyMeasurable)
  exact Eventually.of_forall fun t => by rw [norm_smul, hn]

theorem flowFilter_norm (τ : E → ℝ → E)
    (hn : ∀ A t, ‖τ A t‖ = ‖A‖)
    (φ : ℝ → ℂ) (hφ : Integrable φ volume) (A : E) :
    ‖flowFilter τ φ A‖ ≤ kernelMass φ * ‖A‖ := by
  unfold flowFilter kernelMass
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hφ.norm.mul_const ‖A‖)
    (Eventually.of_forall fun _ => by rw [norm_smul, hn])

theorem weighted_tendsto {I : Type} {l : Filter I} [l.IsCountablyGenerated]
    {U : I → ℝ → E} {u : ℝ → E} (φ : ℝ → ℂ) (hφ : Integrable φ volume)
    (hc : ∀ i, Continuous (U i)) {B : ℝ} (hb : ∀ᶠ i in l, ∀ t, ‖U i t‖ ≤ B)
    (ht : ∀ t, Tendsto (fun i => U i t) l (𝓝 (u t))) :
    Tendsto (fun i => ∫ t, φ t • U i t) l (𝓝 (∫ t, φ t • u t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖φ t‖ * B)
    (Eventually.of_forall fun i => hφ.aestronglyMeasurable.smul (hc i).aestronglyMeasurable)
    ?_ (hφ.norm.mul_const B) (Eventually.of_forall fun t => tendsto_const_nhds.smul (ht t))
  filter_upwards [hb] with i hi
  exact Eventually.of_forall fun t => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hi t) (norm_nonneg _)

theorem norm_eventual_cap {I : Type} {l : Filter I} {A : E} {B : I → E}
    (h : Tendsto B l (𝓝 A)) : ∀ᶠ i in l, ‖B i‖ ≤ ‖A‖ + 1 :=
  h.norm.eventually (ge_mem_nhds (lt_add_one _))

variable {d q : ℕ} 
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hq : 1 ≤ q) {X D D' : Finset (Fin d → ℤ)}
    (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R) (S : ℝ) (hs : 0 ≤ S)
    (ht : SiteStrength Φ S)

include hiso hcomp hdense hΦ hq hr hR hs ht in
theorem thermal_filter_limit {B : Finset (Fin d → ℤ) → E} {A : E}
    (h : Tendsto B atTop (𝓝 A)) (φ : ℝ → ℂ) (hφ : Integrable φ volume) :
    Tendsto (fun D => flowFilter (thermalFinite ι Φ D) φ (B D)) atTop
      (𝓝 (flowFilter (thermalLimit ι Φ) φ A)) := by
  refine weighted_tendsto (U := fun D => thermalFinite ι Φ D (B D)) φ hφ
    (fun D => thermalFinite_continuous ι hiso Φ hq D (B D))
    (B := ‖A‖ + 1) ?_ (thermal_moving ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht h)
  filter_upwards [norm_eventual_cap h] with D hD t
  rw [thermalFinite_norm ι Φ hΦ]
  exact hD

end StationaryStates.Common
