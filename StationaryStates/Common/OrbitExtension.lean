import StationaryStates.Common.OrbitContraction
import StationaryStates.Common.ExtendBound

/-! Extension of the actual local limit to the ambient quasi-local completion.
The parameter is clipped below zero so the family has a total real argument.
Only nonnegative parameters enter its dynamics and semigroup properties. -/
open Filter Topology
noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    {T : FiniteSystem d q} (hc : OrbitCauchy T)
    {r : ℕ}
    (hg : ∀ Y D x, GKForm (T Y D x)) (hq : 1 ≤ q)
    (hdense : Dense (⋃ n : ℕ, Set.range (ι n)))

include hiso hcomp hc hg hq

theorem localOrbitMap_compatible {t : ℝ} (ht : 0 ≤ t) {m n : ℕ} (h : m ≤ n)
    (A : LocalObs (latticeBox d m) q) :
    localOrbitMap ι hiso hcomp hc hg hq n ht (regionEmbed (latticeBox_mono h) q A) =
      localOrbitMap ι hiso hcomp hc hg hq m ht A :=
  orbitLimit_embed ι hiso hcomp hc h A ht

theorem localOrbitMap_bound {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (A : LocalObs (latticeBox d n) q) :
    ‖localOrbitMap ι hiso hcomp hc hg hq n ht A‖ ≤ 1 * ‖A‖ := by
  rw [one_mul]
  exact orbitLimit_norm ι hiso hcomp hc hg hq A ht

def infiniteFlow (t : ℝ) : E →L[ℂ] E :=
  boxFamilyExtend ι hiso hcomp
    (fun n => localOrbitMap ι hiso hcomp hc hg hq n (le_max_left 0 t))
    (localOrbitMap_compatible ι hiso hcomp hc hg hq (le_max_left 0 t)) 1
    (localOrbitMap_bound ι hiso hcomp hc hg hq (le_max_left 0 t))

include hdense

theorem infiniteFlow_apply (A : LocalObs (latticeBox d r) q) {t : ℝ} (ht : 0 ≤ t) :
    infiniteFlow ι hiso hcomp hc hg hq t (ι r A) = orbitLimit ι T A t := by
  unfold infiniteFlow
  rw [boxFamilyExtend_apply ι hiso hcomp _ (localOrbitMap_compatible ι hiso hcomp hc hg hq (le_max_left 0 t)) 1 (localOrbitMap_bound ι hiso hcomp hc hg hq (le_max_left 0 t)) hdense, localOrbitMap_apply]
  exact congrArg (orbitLimit ι T A) (max_eq_right ht)

theorem infiniteFlow_opNorm (t : ℝ) : ‖infiniteFlow ι hiso hcomp hc hg hq t‖ ≤ 1 :=
  boxFamilyExtend_opNorm ι hiso hcomp _ (localOrbitMap_compatible ι hiso hcomp hc hg hq (le_max_left 0 t)) 1 (localOrbitMap_bound ι hiso hcomp hc hg hq (le_max_left 0 t)) hdense zero_le_one

theorem infiniteFlow_contract (t : ℝ) (A : E) :
    ‖infiniteFlow ι hiso hcomp hc hg hq t A‖ ≤ ‖A‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    ((mul_le_mul_of_nonneg_right (infiniteFlow_opNorm ι hiso hcomp hc hg hq hdense t)
      (norm_nonneg A)).trans_eq (one_mul _))

theorem infiniteFlow_one {t : ℝ} (ht : 0 ≤ t) :
    infiniteFlow ι hiso hcomp hc hg hq t 1 = 1 := by
  rw [← map_one (ι 0), infiniteFlow_apply ι hiso hcomp hc hg hq hdense _ ht,
    orbitLimit_one ι hiso hcomp hc hg _ ht, map_one]

theorem infiniteFlow_zero :
    infiniteFlow ι hiso hcomp hc hg hq 0 = ContinuousLinearMap.id ℂ E := by
  refine denseBoxes_ext ι hdense _ _ ?_
  intro n A
  rw [infiniteFlow_apply ι hiso hcomp hc hg hq hdense A le_rfl,
    orbitLimit_zero ι hiso hcomp hc A]
  rfl

theorem infiniteFlow_tendsto (A : LocalObs (latticeBox d r) q) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun H => orbitApprox ι T A H t) atTop
      (𝓝 (infiniteFlow ι hiso hcomp hc hg hq t (ι r A))) := by
  rw [infiniteFlow_apply ι hiso hcomp hc hg hq hdense A ht]
  exact orbitLimit_tendsto ι hiso hcomp hc A ht

theorem infiniteFlow_uniform (A : LocalObs (latticeBox d r) q) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    TendstoUniformlyOn (orbitApprox ι T A)
      (fun t => infiniteFlow ι hiso hcomp hc hg hq t (ι r A)) atTop (Set.Icc 0 t₀) := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (orbitLimit_uniform ι hiso hcomp hc A ht₀) ε hε] with n hn
  intro t ht
  rw [infiniteFlow_apply ι hiso hcomp hc hg hq hdense A ht.1]
  exact hn t ht

end StationaryStates.Common
