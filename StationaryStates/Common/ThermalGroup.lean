import StationaryStates.Common.ThermalProduct
import StationaryStates.Common.ThermalLimit

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (hq : 1 ≤ q) {X D D' : Finset (Fin d → ℤ)}
    (R : ℕ) (hr : InteractionRange Φ R) (hR : 1 ≤ R) (S : ℝ) (hs : 0 ≤ S)
    (ht : SiteStrength Φ S)

include hiso hcomp hdense hΦ hq hr hR hs ht

theorem thermal_norm (A : E) (t : ℝ) : ‖thermalLimit ι Φ A t‖ = ‖A‖ := by
  exact tendsto_nhds_unique_of_eventuallyEq
    (thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A t).norm tendsto_const_nhds
    (Eventually.of_forall fun D => thermalFinite_norm ι Φ hΦ D A t)

theorem thermal_moving {B : Finset (Fin d → ℤ) → E} {A : E}
    (h : Tendsto B atTop (𝓝 A)) (t : ℝ) :
    Tendsto (fun D => thermalFinite ι Φ D (B D) t) atTop (𝓝 (thermalLimit ι Φ A t)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have hε := half_pos he
  filter_upwards [Metric.tendsto_nhds.mp h _ hε,
    Metric.tendsto_nhds.mp (thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A t) _ hε]
      with D h₁ h₂
  apply lt_of_le_of_lt (dist_triangle _ (thermalFinite ι Φ D A t) _)
  rw [thermalFinite_dist ι Φ hΦ]
  exact lt_of_lt_of_eq (add_lt_add h₁ h₂) (add_halves ε)

theorem thermal_group (A : E) (t s : ℝ) :
    thermalLimit ι Φ A (t+s) = thermalLimit ι Φ (thermalLimit ι Φ A s) t :=
  tendsto_nhds_unique_of_eventuallyEq
    (thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A (t+s))
    (thermal_moving ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht (thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A s) t)
    (Eventually.of_forall fun D => thermalFinite_group ι Φ D A t s)

theorem thermal_zero (A : E) : thermalLimit ι Φ A 0 = A :=
  tendsto_nhds_unique_of_eventuallyEq
    (thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A 0) tendsto_const_nhds
    (Eventually.of_forall fun D => thermalFinite_zero ι Φ D A)

theorem thermal_mul (A B : E) (t : ℝ) :
    thermalLimit ι Φ (A*B) t = thermalLimit ι Φ A t * thermalLimit ι Φ B t :=
  tendsto_nhds_unique_of_eventuallyEq
    (thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht (A*B) t)
    ((thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A t).mul (thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht B t))
    (Eventually.of_forall fun D => thermalFinite_mul ι Φ D A B t)

theorem thermal_star (A : E) (t : ℝ) :
    thermalLimit ι Φ (star A) t = star (thermalLimit ι Φ A t) :=
  tendsto_nhds_unique_of_eventuallyEq
    (thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht (star A) t) (thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A t).star
    (Eventually.of_forall fun D => thermalFinite_star ι Φ hΦ D A t)

theorem thermal_add (A B : E) (t : ℝ) :
    thermalLimit ι Φ (A+B) t = thermalLimit ι Φ A t + thermalLimit ι Φ B t := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht (A+B) t)
    ((thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A t).add (thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht B t))
  exact Eventually.of_forall (fun D => by simp only [thermalFinite, mul_add, add_mul])

theorem thermal_smul (z : ℂ) (A : E) (t : ℝ) :
    thermalLimit ι Φ (z • A) t = z • thermalLimit ι Φ A t := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht (z • A) t)
    ((tendsto_const_nhds (x := z)).smul (thermal_tendsto ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A t))
  exact Eventually.of_forall (fun D => by simp only [thermalFinite, mul_smul_comm, smul_mul_assoc])

def thermalAutomorphism (t : ℝ) : E ≃⋆ₐ[ℂ] E where
  toFun A := thermalLimit ι Φ A t
  invFun A := thermalLimit ι Φ A (-t)
  left_inv A := by dsimp only; rw [← thermal_group ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht, neg_add_cancel, thermal_zero ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht]
  right_inv A := by dsimp only; rw [← thermal_group ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht, add_neg_cancel, thermal_zero ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht]
  map_mul' A B := thermal_mul ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A B t
  map_star' A := thermal_star ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A t
  map_add' A B := thermal_add ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht A B t
  map_smul' z A := thermal_smul ι hiso hcomp hdense Φ hΦ hq R hr hR S hs ht z A t

end StationaryStates.Common
