import StationaryStates.Common.SiteLimitLocality

/-! B v4 L627. First extend the module identity from inner inputs to arbitrary
matrices, then pass to arbitrary elements of the completion on both sides. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {D Y W : Finset (Fin d → ℤ)} {x : Fin d → ℤ}

theorem boxSupported_right_module {f : D ⊆ W} (g : Y ⊆ W) (hd : Disjoint D Y)
    {P : LocalObs W q →ₗ[ℂ] LocalObs W q} (hp : BoxSupported f P)
    (A : LocalObs W q) (B : LocalObs Y q) :
    P (A * regionEmbed g q B) = P A * regionEmbed g q B := by
  rw [Matrix.matrix_eq_sum_single A, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [single_region_split f Finset.sdiff_subset rfl q i j,
    supported_triple_left hp Finset.sdiff_subset g Finset.disjoint_sdiff hd,
    hp.2]

variable {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    (hdense : Dense (⋃ n, Set.range (ι n)))
    (T : FiniteSystem d q) (hc : SystemCompatible T)
    {M : ℝ} (hb : SystemBound T M) (hs : SystemSupport T) (hx : x ∈ D)

/-- The exterior algebra is the norm closure of the union of local exterior algebras. -/
def quasiExterior (D : Finset (Fin d → ℤ)) : Set E :=
  closure {B : E | ∃ Y, Disjoint D Y ∧ B ∈ Set.range (regionToAmbient ι Y)}

theorem quasiExterior_of_disjoint (hd : Disjoint D Y) (A : LocalObs Y q) :
    regionToAmbient ι Y A ∈ quasiExterior ι D :=
  subset_closure ⟨Y,hd,A,rfl⟩

include hiso hcomp hdense hc hb hs hx

theorem quasiSite_module_local (hd : Disjoint D Y) (A : E) (B : LocalObs Y q) :
    quasiSite ι T D x (A * regionToAmbient ι Y B) =
      quasiSite ι T D x A * regionToAmbient ι Y B := by
  let P := quasiSite ι T D x
  let b := regionToAmbient ι Y B
  have hclosed : IsClosed {a | P (a * b) = P a * b} :=
    isClosed_eq (P.continuous.comp (continuous_id.mul continuous_const))
      (P.continuous.mul continuous_const)
  refine closure_minimal ?_ hclosed (hdense A)
  intro a ha
  obtain ⟨r,C,rfl⟩ := Set.mem_iUnion.mp ha
  obtain ⟨n,h,hU⟩ := siteCover_exists (D ∪ Y) r
  obtain ⟨hD,hY⟩ := Finset.union_subset_iff.mp hU
  change quasiSite ι T D x (ι r C * regionToAmbient ι Y B) =
    quasiSite ι T D x (ι r C) * regionToAmbient ι Y B
  rw [← hcomp h, regionToAmbient_eq ι hcomp hY, ← map_mul,
    quasiSite_apply ι hiso hcomp hdense T hc hb hx hD,
    quasiSite_apply ι hiso hcomp hdense T hc hb hx hD,
    boxSupported_right_module hY hd (hs _ _ hD x hx), map_mul]

theorem quasiSite_module (A : E) {B : E} (hB : B ∈ quasiExterior ι D) :
    quasiSite ι T D x (A * B) = quasiSite ι T D x A * B := by
  let P := quasiSite ι T D x
  have hclosed : IsClosed {b | P (A * b) = P A * b} :=
    isClosed_eq (P.continuous.comp (continuous_const.mul continuous_id))
      (continuous_const.mul continuous_id)
  refine closure_minimal ?_ hclosed hB
  rintro _ ⟨Y,hY,C,rfl⟩
  exact quasiSite_module_local ι hiso hcomp hdense T hc hb hs hx hY A C

end StationaryStates.Common
