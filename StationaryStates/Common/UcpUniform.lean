import StationaryStates.Common.UcpRegion
import StationaryStates.Common.OrbitStrong

/-! Uniform convergence on bounded time windows for all quasi-local inputs.
The input is also allowed to vary with the finite volume. -/
noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Topology Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    {T : FiniteSystem d q} (hs : SystemCompatible T) {M : ℝ} (hb : SystemBound T M)
    (hc : OrbitCauchy T) (hg : ∀ Y D x, GKForm (T Y D x)) (hq : 1 ≤ q)

include hdense hs hb

theorem ambientFlow_uniform (x : E) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    TendstoUniformlyOn (fun H t => ambientFlow ι T H t x)
      (fun t => infiniteFlow ι hiso hcomp hc hg hq t x) atTop (Set.Icc 0 t₀) := by
  refine denseBoxes_uniformLimit ι hdense (infiniteFlow ι hiso hcomp hc hg hq)
    (ambientFlow ι T) (Set.Icc 0 t₀)
    (fun t _ => infiniteFlow_opNorm ι hiso hcomp hc hg hq hdense t)
    (Eventually.of_forall fun H _ ht =>
      (ambientFlow_ucp ι hiso hcomp hdense T hs hb hg H ht.1).2.2) ?_ x
  intro r A
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [eventually_ge_atTop r, Metric.tendstoUniformlyOn_iff.mp
    (infiniteFlow_uniform ι hiso hcomp hc hg hq hdense A ht₀) ε hε] with H hH h
  intro t ht
  rw [ambientFlow_trajectory ι hiso hcomp hdense T hs hb hH]
  specialize h t ht
  rw [orbitApprox_of_le ι A hH] at h
  exact h

theorem ambientFlow_uniform_varying {x : E} {X : ℕ → E} (hx : Tendsto X atTop (𝓝 x))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    TendstoUniformlyOn (fun H t => ambientFlow ι T H t (X H))
      (fun t => infiniteFlow ι hiso hcomp hc hg hq t x) atTop (Set.Icc 0 t₀) := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  have he : 0 < ε/2 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (ambientFlow_uniform ι hiso hcomp hdense hs hb hc hg hq x ht₀) _ he,
    Metric.tendsto_nhds.mp hx _ he] with H hh hh'
  intro t ht
  have hl := (boxContract_dist _ (ambientFlow_ucp ι hiso hcomp hdense T hs hb hg H ht.1).2.2
    x (X H)).trans_lt ((dist_comm x (X H)).trans_lt hh')
  exact (dist_triangle _ (ambientFlow ι T H t x) _).trans_lt
    ((add_lt_add (hh t ht) hl).trans_eq (add_halves ε))

theorem ambientFlow_tendsto (x : E) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun H => ambientFlow ι T H t x)
      atTop (𝓝 (infiniteFlow ι hiso hcomp hc hg hq t x)) :=
  (ambientFlow_uniform ι hiso hcomp hdense hs hb hc hg hq x ht).tendsto_at
    (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩)

end StationaryStates.Common
