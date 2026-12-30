import StationaryStates.Common.OrbitMoving

/-! Semigroup law from the moving-input convergence theorem. -/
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

theorem orbit_opExp_add {I : Type} [Fintype I] [DecidableEq I]
    (L : Obs I →ₗ[ℂ] Obs I) (A : Obs I) (t s : ℝ) :
    opExp (t + s) L A = opExp t L (opExp s L A) := by
  letI : IsTopologicalRing (Obs I →L[ℂ] Obs I) :=
    @NonUnitalSeminormedRing.toIsTopologicalRing (Obs I →L[ℂ] Obs I) _
  let U := L.toContinuousLinearMap
  have he (t : ℝ) (P : Obs I) : opExp t L P = NormedSpace.exp (t • U) P := by
    have hs : (t : ℂ) • U = t • U := by
      ext1 P
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, Complex.coe_smul]
    rw [opExp_l2_apply, ← hs]
  have hadd : (t + s) • U = t • U + s • U := by
    ext1 P
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, add_smul]
  have hcom : Commute (t • U) (s • U) := by
    show (t • U) * (s • U) = (s • U) * (t • U)
    ext1 P
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
      U.map_smul_of_tower, smul_smul, mul_comm s t]
  rw [he, he, he, hadd]
  exact congrArg (fun P : Obs I →L[ℂ] Obs I => P A)
    (NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcom
      ((NormedSpace.expSeries_radius_eq_top ℝ (Obs I →L[ℂ] Obs I)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ (Obs I →L[ℂ] Obs I)).symm ▸ edist_lt_top _ _))

theorem interiorTrajectory_add (A : LocalObs (latticeBox d r) q)
    {H : ℕ} (hr : r ≤ H) (t s : ℝ) :
    interiorTrajectory T A H hr (t + s) =
      interiorTrajectory T (interiorTrajectory T A H hr s) H le_rfl t := by
  unfold interiorTrajectory
  rw [regionEmbed_self, orbit_opExp_add]

include hiso hcomp hc hg hq hdense

theorem infiniteFlow_add_local (A : LocalObs (latticeBox d r) q)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    infiniteFlow ι hiso hcomp hc hg hq (t+s) (ι r A) =
      infiniteFlow ι hiso hcomp hc hg hq t (infiniteFlow ι hiso hcomp hc hg hq s (ι r A)) := by
  let B := fun H : ℕ => if h : r ≤ H then interiorTrajectory T A H h s else 0
  have hb : Tendsto (fun H => ι H (B H)) atTop
      (𝓝 (infiniteFlow ι hiso hcomp hc hg hq s (ι r A))) := by
    refine (infiniteFlow_tendsto ι hiso hcomp hc hg hq hdense A hs).congr' ?_
    filter_upwards [eventually_ge_atTop r] with H h
    simp only [B, orbitApprox_of_le ι A h, dif_pos h]
  refine tendsto_nhds_unique_of_eventuallyEq
    (infiniteFlow_tendsto ι hiso hcomp hc hg hq hdense A (add_nonneg ht hs))
    (infiniteFlow_moving ι hiso hcomp hc hg hq hdense B hb ht) ?_
  filter_upwards [eventually_ge_atTop r] with H h
  simp only [B, orbitApprox_of_le ι A h, dif_pos h]
  rw [interiorTrajectory_add]

theorem infiniteFlow_add {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    infiniteFlow ι hiso hcomp hc hg hq (t+s) =
      (infiniteFlow ι hiso hcomp hc hg hq t).comp (infiniteFlow ι hiso hcomp hc hg hq s) :=
  denseBoxes_ext ι hdense _ _ (fun _ A =>
    infiniteFlow_add_local ι hiso hcomp hc hg hq hdense A ht hs)

end StationaryStates.Common
