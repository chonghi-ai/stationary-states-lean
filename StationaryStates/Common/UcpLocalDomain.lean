import StationaryStates.Common.UcpGenerator
import StationaryStates.Common.SiteLimitConvergence

/-! A Proposition 2.4, local domain and generator identity. The single-site sum
is the actual convergent sum and no derivative is assumed. -/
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
    {T : FiniteSystem d q} (hc : SystemCompatible T) {M : ℝ} (hb : SystemBound T M)
    (ho : OrbitCauchy T) (hg : ∀ Y D x, GKForm (T Y D x)) (hq : 1 ≤ q)
    {e : ℕ → ℝ} (hl : SystemLocality T e) (hs : SystemSupport T) (h1 : SystemKillsOne T)
    (he0 : ∀ j, 0 ≤ e j) (hd : 1 ≤ d) (K c : ℝ) (hK : 0 < K) (hct : 0 < c)
    (hdecay : ∀ j : ℕ, e j ≤ K * (1 + (j : ℝ))^d * Real.exp (-c*j))

include hdense hc hb hl hs h1 he0 hd hK hct hdecay

theorem infiniteFlow_integral (r : ℕ) (A : LocalObs (latticeBox d r) q)
    {t : ℝ} (ht : 0 ≤ t) :
    infiniteFlow ι hiso hcomp ho hg hq t (ι r A) - ι r A =
      ∫ u in (0 : ℝ)..t, infiniteFlow ι hiso hcomp ho hg hq u (latticeGenerator ι T (ι r A)) :=
  infiniteFlow_integral_of_tendsto ι hiso hcomp hdense hc hb ho hg hq
    (ambientGenerator_tendsto ι hiso hcomp hdense T hc hb hl hs h1 he0 hd K c hK hct hdecay r A) ht

theorem infiniteFlow_generator (r : ℕ) (A : LocalObs (latticeBox d r) q) :
    HasDerivWithinAt (fun u => infiniteFlow ι hiso hcomp ho hg hq u (ι r A))
      (latticeGenerator ι T (ι r A)) (Set.Ici 0) 0 :=
  infiniteFlow_generator_of_tendsto ι hiso hcomp hdense hc hb ho hg hq
    (ambientGenerator_tendsto ι hiso hcomp hdense T hc hb hl hs h1 he0 hd K c hK hct hdecay r A)

theorem infiniteFlow_local_domain (x : E) (hx : x ∈ ⋃ r, Set.range (ι r)) :
    DifferentiableWithinAt ℝ (fun u => infiniteFlow ι hiso hcomp ho hg hq u x) (Set.Ici 0) 0 ∧
      derivWithin (fun u => infiniteFlow ι hiso hcomp ho hg hq u x) (Set.Ici 0) 0 =
        latticeGenerator ι T x := by
  obtain ⟨r,A,rfl⟩ := Set.mem_iUnion.mp hx
  have h := infiniteFlow_generator ι hiso hcomp hdense hc hb ho hg hq hl hs h1 he0
    hd K c hK hct hdecay r A
  exact ⟨h.differentiableWithinAt, h.derivWithin (uniqueDiffWithinAt_Ici 0)⟩

end StationaryStates.Common
