import StationaryStates.Common.SiteLimitStage

/-! The finite-region generator on the entire algebra, characterized on all large enough boxes. -/

noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator Topology
open Filter

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n : ℕ, Set.range (ι n)))
    (T : FiniteSystem d q) (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M)
    {D D' : Finset (Fin d → ℤ)} {x : Fin d → ℤ} (hx : x ∈ D)

/-- The choice is pinned down by its values on the dense local union. -/
def quasiSite (D : Finset (Fin d → ℤ)) (x : Fin d → ℤ) : E →L[ℂ] E := by
  classical
  exact if h : ∃ F : E →L[ℂ] E, ∀ n A, F (ι n A) = siteStage ι T D x n A then h.choose else 0

include hiso hcomp hdense hc hb hx in
theorem quasiSite_stage (n : ℕ) (A : LocalObs (latticeBox d n) q) :
    quasiSite ι T D x (ι n A) = siteStage ι T D x n A := by
  have h : ∃ F : E →L[ℂ] E, ∀ n A, F (ι n A) = siteStage ι T D x n A :=
    ⟨_, boxFamilyExtend_apply ι hiso hcomp (siteStage ι T D x)
      (siteStage_compat ι hcomp T hc hx) M (siteStage_bound ι hiso hcomp T hb hx) hdense⟩
  rw [quasiSite, dif_pos h]
  exact h.choose_spec n A

include hiso hcomp hdense hc hb hx in
theorem quasiSite_apply {n : ℕ} (hD : D ⊆ latticeBox d n) (A : LocalObs (latticeBox d n) q) :
    quasiSite ι T D x (ι n A) = ι n (T (latticeBox d n) D x A) := by
  rw [quasiSite_stage ι hiso hcomp hdense T hc hb hx,
    siteStage_apply ι hcomp T hc hx (le_refl n) hD, regionEmbed_self]

include hiso hcomp hdense hc hb hx in
theorem quasiSite_bound : ‖quasiSite ι T D x‖ ≤ M := by
  have heq := boxFamilyExtend_unique ι hiso hcomp (siteStage ι T D x)
    (siteStage_compat ι hcomp T hc hx) M (siteStage_bound ι hiso hcomp T hb hx) hdense
    (quasiSite ι T D x) (quasiSite_stage ι hiso hcomp hdense T hc hb hx)
  rw [heq]
  exact boxFamilyExtend_opNorm ι hiso hcomp _ _ _ _ hdense
    ((norm_nonneg (T D D x).toContinuousLinearMap).trans (hb D D (Finset.Subset.refl D) x hx))

include hiso hcomp hdense hc hb hx in
theorem quasiSite_one (h1 : SystemKillsOne T) : quasiSite ι T D x 1 = 0 := by
  obtain ⟨n,_,hn⟩ := siteCover_exists D 0
  rw [← map_one (ι n), quasiSite_apply ι hiso hcomp hdense T hc hb hx hn,
    h1 _ _ hn _ hx, map_zero]

include hcomp hdense in
theorem denseBoxes_ext_above (D : Finset (Fin d → ℤ)) (P Q : E →L[ℂ] E)
    (heq : ∀ n, D ⊆ latticeBox d n → ∀ A, P (ι n A) = Q (ι n A)) : P = Q := by
  apply denseBoxes_ext ι hdense
  intro n A
  obtain ⟨m,h,hD⟩ := siteCover_exists D n
  rw [← hcomp h, heq m hD]

include hiso hcomp hdense in
theorem denseBoxes_opNorm_above (D : Finset (Fin d → ℤ)) (P : E →L[ℂ] E)
    (C : ℝ) (hC : 0 ≤ C)
    (he : ∀ n, D ⊆ latticeBox d n → ∀ A, ‖P (ι n A)‖ ≤ C * ‖A‖) : ‖P‖ ≤ C := by
  apply P.opNorm_le_bound hC
  intro x
  have hclosed : IsClosed {z : E | ‖P z‖ ≤ C * ‖z‖} :=
    isClosed_le P.continuous.norm (continuous_const.mul continuous_norm)
  refine closure_minimal ?_ hclosed (hdense x)
  intro z hz
  obtain ⟨n, A, rfl⟩ := Set.mem_iUnion.mp hz
  obtain ⟨m,h,hD⟩ := siteCover_exists D n
  change ‖P (ι n A)‖ ≤ C * ‖ι n A‖
  rw [← hcomp h, hiso]
  exact he m hD _

end StationaryStates.Common
