import StationaryStates.Common.UcpLocalDomain

/-! A Proposition 2.4, invariance implies stationarity on all local observables.
This implication holds for every continuous linear functional. -/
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

theorem infiniteFlow_invariant_stationary (ν : E →L[ℂ] ℂ)
    (hinv : ∀ t : ℝ, 0 ≤ t → ∀ x, ν (infiniteFlow ι hiso hcomp ho hg hq t x) = ν x) :
    ∀ r A, ν (latticeGenerator ι T (ι r A)) = 0 := by
  intro r A
  have h := infiniteFlow_generator ι hiso hcomp hdense hc hb ho hg hq hl hs h1 he0
    hd K c hK hct hdecay r A
  have hv : HasDerivWithinAt (fun t => ν (infiniteFlow ι hiso hcomp ho hg hq t (ι r A)))
      (ν (latticeGenerator ι T (ι r A))) (Set.Ici 0) 0 :=
    (ν.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 h
  have he : HasDerivWithinAt (fun _ : ℝ => ν (ι r A))
      (ν (latticeGenerator ι T (ι r A))) (Set.Ici 0) 0 :=
    hv.congr (fun t ht => (hinv t ht _).symm) (hinv 0 le_rfl _).symm
  exact (he.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    ((hasDerivAt_const (0 : ℝ) (ν (ι r A))).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))

end StationaryStates.Common
