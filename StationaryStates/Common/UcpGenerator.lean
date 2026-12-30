import StationaryStates.Common.UcpIntegral

/-! Convergence of the generator on one vector suffices for the integral identity
and right derivative on that vector. No domain assumption is used. -/
noncomputable section
namespace StationaryStates.Common

open Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    {T : FiniteSystem d q} (hs : SystemCompatible T) {M : ℝ} (hb : SystemBound T M)
    (hc : OrbitCauchy T) (hg : ∀ Y D x, GKForm (T Y D x)) (hq : 1 ≤ q)
    {x y : E} (hy : Tendsto (fun H => ambientGenerator ι T H x) atTop (𝓝 y))

include hdense hs hb hy

theorem infiniteFlow_integral_of_tendsto {t : ℝ} (ht : 0 ≤ t) :
    infiniteFlow ι hiso hcomp hc hg hq t x - x =
      ∫ u in (0 : ℝ)..t, infiniteFlow ι hiso hcomp hc hg hq u y := by
  have hi := uniform_interval_integrals ht
    (fun H => ambientExp_continuous (ambientGenerator ι T H) (ambientGenerator ι T H x))
    (infiniteFlow_continuousOn ι hiso hcomp hc hg hq hdense y)
    (ambientFlow_uniform_varying ι hiso hcomp hdense hs hb hc hg hq hy ht)
  have ht' := (ambientFlow_tendsto ι hiso hcomp hdense hs hb hc hg hq x ht).sub
    (tendsto_const_nhds (x := x))
  exact tendsto_nhds_unique_of_eventuallyEq ht' hi
    (Eventually.of_forall fun H => ambientExp_integral (ambientGenerator ι T H) x t)

theorem infiniteFlow_derivative_of_tendsto {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => infiniteFlow ι hiso hcomp hc hg hq u x)
      (infiniteFlow ι hiso hcomp hc hg hq t y) (Set.Ici 0) t := by
  refine positive_orbit_derivative
    (infiniteFlow_continuousOn ι hiso hcomp hc hg hq hdense y) ?_ ht
  intro s h
  rw [infiniteFlow_zero ι hiso hcomp hc hg hq hdense, ContinuousLinearMap.id_apply]
  exact infiniteFlow_integral_of_tendsto ι hiso hcomp hdense hs hb hc hg hq hy h

theorem infiniteFlow_generator_of_tendsto :
    HasDerivWithinAt (fun u => infiniteFlow ι hiso hcomp hc hg hq u x) y (Set.Ici 0) 0 := by
  have h := infiniteFlow_derivative_of_tendsto ι hiso hcomp hdense hs hb hc hg hq hy le_rfl
  rw [infiniteFlow_zero ι hiso hcomp hc hg hq hdense, ContinuousLinearMap.id_apply] at h
  exact h

end StationaryStates.Common
