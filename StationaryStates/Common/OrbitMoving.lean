import StationaryStates.Common.OrbitStrong

/-! A finite observable may vary with the working volume provided its embedded
value converges. Approximate the limit by a *fixed* local input before passing
to the volume limit. -/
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

include hiso hcomp hg in
theorem orbitApprox_dist (A : LocalObs (latticeBox d r) q) {H : ℕ} (h : r ≤ H)
    (B : LocalObs (latticeBox d H) q) {t : ℝ} (ht : 0 ≤ t) :
    dist (orbitApprox ι T A H t) (ι H (interiorTrajectory T B H le_rfl t)) ≤
      dist (ι r A) (ι H B) := by
  rw [orbitApprox_of_le ι _ h, ← hcomp h A, dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub,
    hiso, hiso, interiorTrajectory, interiorTrajectory, regionEmbed_self, ← map_sub]
  exact (system_subsum_ucp hg (bulkInterior d H) (latticeBox d H)
    (fun _ => latticeBox d H) id ht).2.2 _

include hiso hcomp hc hg hq hdense

theorem infiniteFlow_moving_uniform
    (B : ∀ H : ℕ, LocalObs (latticeBox d H) q) {x : E}
    (hB : Tendsto (fun H => ι H (B H)) atTop (𝓝 x)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    TendstoUniformlyOn (fun H t => ι H (interiorTrajectory T (B H) H le_rfl t))
      (fun t => infiniteFlow ι hiso hcomp hc hg hq t x) atTop (Set.Icc 0 t₀) := by
  let P := infiniteFlow ι hiso hcomp hc hg hq
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  have hfour : 0 < ε / 4 := by positivity
  obtain ⟨r, A, hA⟩ := denseBoxes_approx ι hdense x hfour
  have hA' := Metric.tendstoUniformlyOn_iff.mp
    (infiniteFlow_uniform ι hiso hcomp hc hg hq hdense A ht₀) _ hfour
  have hB' := Metric.tendsto_nhds.mp hB _ hfour
  filter_upwards [hA', hB', eventually_ge_atTop r] with H hu hb hr
  intro t ht
  have h₁ : dist (P t x) (P t (ι r A)) < ε / 4 :=
    (infiniteFlow_dist ι hiso hcomp hc hg hq hdense t x (ι r A)).trans_lt
      ((dist_comm x (ι r A)).trans_lt hA)
  have h₂ : dist (P t (ι r A)) (orbitApprox ι T A H t) < ε / 4 := hu t ht
  have h₃ := (orbitApprox_dist ι hiso hcomp hg A hr (B H) ht.1).trans
    (dist_triangle _ x _)
  rw [dist_comm x (ι H (B H))] at h₃
  let y := ι H (interiorTrajectory T (B H) H le_rfl t)
  have hall : dist (P t x) y ≤
      dist (P t x) (P t (ι r A)) + dist (P t (ι r A)) (orbitApprox ι T A H t) +
        dist (orbitApprox ι T A H t) y := by
    exact (dist_triangle _ (orbitApprox ι T A H t) _).trans
      (add_le_add (dist_triangle _ (P t (ι r A)) _) le_rfl)
  apply hall.trans_lt
  change dist (ι H (B H)) x < ε / 4 at hb
  change dist _ y ≤ _ at h₃
  linarith only [h₁, h₂, h₃, hA, hb]

theorem infiniteFlow_moving
    (B : ∀ H : ℕ, LocalObs (latticeBox d H) q) {x : E}
    (hB : Tendsto (fun H => ι H (B H)) atTop (𝓝 x)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun H => ι H (interiorTrajectory T (B H) H le_rfl t)) atTop
      (𝓝 (infiniteFlow ι hiso hcomp hc hg hq t x)) :=
  (infiniteFlow_moving_uniform ι hiso hcomp hc hg hq hdense B hB ht).tendsto_at
    (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩)

end StationaryStates.Common
