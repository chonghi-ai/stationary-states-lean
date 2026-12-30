import StationaryStates.Common.OrbitExtension
import StationaryStates.Common.OrbitTime
import StationaryStates.Common.ExtendOrbit

/-! Strong continuity of the extended operators and uniqueness of their action
on the basis of their finite-volume limits. -/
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

include hiso hcomp hc hg hq hdense

theorem infiniteFlow_continuousOn (x : E) :
    ContinuousOn (fun t => infiniteFlow ι hiso hcomp hc hg hq t x) (Set.Ici 0) := by
  refine denseBoxes_strongContinuousOn ι hdense (infiniteFlow ι hiso hcomp hc hg hq)
    _ (fun t _ => infiniteFlow_opNorm ι hiso hcomp hc hg hq hdense t) ?_ x
  intro n A
  exact (orbitLimit_continuousOn ι hiso hcomp hc A).congr
    (fun _ ht => infiniteFlow_apply ι hiso hcomp hc hg hq hdense A ht)

theorem infiniteFlow_dist (t : ℝ) (x y : E) :
    dist (infiniteFlow ι hiso hcomp hc hg hq t x)
      (infiniteFlow ι hiso hcomp hc hg hq t y) ≤ dist x y :=
  boxContract_dist _ (infiniteFlow_opNorm ι hiso hcomp hc hg hq hdense t) x y

theorem infiniteFlow_unique_limit (P : E →L[ℂ] E) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ n A, Tendsto (fun H => orbitApprox ι T A H t) atTop (𝓝 (P (ι n A)))) :
    P = infiniteFlow ι hiso hcomp hc hg hq t :=
  denseBoxes_ext ι hdense P _ fun n A => tendsto_nhds_unique (h n A)
    (infiniteFlow_tendsto ι hiso hcomp hc hg hq hdense A ht)

end StationaryStates.Common
