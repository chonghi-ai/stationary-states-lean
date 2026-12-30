import StationaryStates.Common.Generator

/-! Both the finite jump sum and the drift are extended by the identity.
The active and complementary partial traces concern the same output matrix. -/

noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Classical

variable {S κ : Type} [DecidableEq S] [Fintype κ] {X Y Z : Finset S} {q : ℕ}
  {V : κ → LocalObs X q} {K : LocalObs X q}

theorem driftEq_extend (h : X ⊆ Y) (hK : DriftEq V K) :
    DriftEq (extendKraus h V) (regionEmbed h q K) := by
  unfold DriftEq at *
  simpa only [map_add, map_sum, map_mul, ← Matrix.star_eq_conjTranspose, map_star,
    extendKraus] using congrArg (regionEmbed h q) hK

/-- On the embedded algebra of X, the action is the embedded smaller generator. -/
theorem genMap_inside (h : X ⊆ Y) (V : κ → LocalObs X q) (K A : LocalObs X q) :
    genMap (extendKraus h V) (regionEmbed h q K) (regionEmbed h q A) =
      regionEmbed h q (genMap V K A) := by
  simp only [genMap_apply, krausMap_inside, map_sub, map_mul,
    ← Matrix.star_eq_conjTranspose, map_star]

/-- The matrix A may involve all sites of Y. Only B has to be disjoint from X. -/
theorem genMap_mul_disjoint (h : X ⊆ Y) (g : Z ⊆ Y) (hd : Disjoint X Z)
    (V : κ → LocalObs X q) (K : LocalObs X q) (A : LocalObs Y q) (B : LocalObs Z q) :
    genMap (extendKraus h V) (regionEmbed h q K) (A * regionEmbed g q B) =
      genMap (extendKraus h V) (regionEmbed h q K) A * regionEmbed g q B := by
  rw [genMap_apply, genMap_apply, krausMap_mul_disjoint h g hd, sub_mul, sub_mul,
    ← Matrix.mul_assoc, (regionEmbed_commute h g hd K B).symm.right_comm A]

theorem genMap_disjoint (h : X ⊆ Y) (g : Z ⊆ Y) (hd : Disjoint X Z)
    (hK : DriftEq V K) (B : LocalObs Z q) :
    genMap (extendKraus h V) (regionEmbed h q K) (regionEmbed g q B) = 0 := by
  simpa only [Matrix.one_mul, genMap_one (driftEq_extend h hK), Matrix.zero_mul] using
    genMap_mul_disjoint h g hd V K 1 B

/-- Active restriction: dualize the exact relation on embedded observables. -/
theorem partialTrace_preGen (h : X ⊆ Y) (V : κ → LocalObs X q) (K : LocalObs X q)
    (R : LocalObs Y q) :
    partialTrace h q (preGenMap (extendKraus h V) (regionEmbed h q K) R) =
      preGenMap V K (partialTrace h q R) := by
  apply eq_of_trace_tests
  intro A
  rw [partialTrace_pairing, genMap_dual (extendKraus h V) (regionEmbed h q K),
    genMap_inside, genMap_dual V K, partialTrace_pairing]

/-- A disjoint restriction of the predual output vanishes as a matrix. -/
theorem partialTrace_preGen_disjoint (h : X ⊆ Y) (g : Z ⊆ Y) (hd : Disjoint X Z)
    (hK : DriftEq V K) (R : LocalObs Y q) :
    partialTrace g q (preGenMap (extendKraus h V) (regionEmbed h q K) R) = 0 := by
  apply eq_of_trace_tests
  intro B
  rw [partialTrace_pairing, genMap_dual (extendKraus h V) (regionEmbed h q K),
    genMap_disjoint h g hd hK, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, Matrix.trace_zero]

theorem partialTrace_preGen_complement (h : X ⊆ Y) (hK : DriftEq V K) (R : LocalObs Y q) :
    partialTrace (show Y \ X ⊆ Y from Finset.sdiff_subset) q
      (preGenMap (extendKraus h V) (regionEmbed h q K) R) = 0 :=
  partialTrace_preGen_disjoint h Finset.sdiff_subset Finset.disjoint_sdiff hK R

/-- Extension to the same region preserves both bundled linear maps. -/
theorem genMap_full (V : κ → LocalObs X q) (K : LocalObs X q) :
    let h := Finset.Subset.refl X
    genMap (extendKraus h V) (regionEmbed h q K) = genMap V K ∧
    preGenMap (extendKraus h V) (regionEmbed h q K) = preGenMap V K := by
  intro h
  have e : extendKraus h V = V := funext fun i => regionEmbed_self X (V i)
  rw [e, regionEmbed_self]
  exact ⟨rfl, rfl⟩

/-- For empty support both maps vanish on the entire ambient volume. -/
theorem genMap_empty {W : κ → LocalObs (∅ : Finset S) q}
    {D : LocalObs (∅ : Finset S) q} (hD : DriftEq W D) (Y : Finset S) :
    let h := Finset.empty_subset Y
    genMap (extendKraus h W) (regionEmbed h q D) = 0 ∧
    preGenMap (extendKraus h W) (regionEmbed h q D) = 0 := by
  intro h
  constructor
  · apply LinearMap.ext
    intro A
    simpa only [regionEmbed_self, LinearMap.zero_apply] using
      genMap_disjoint h (Finset.Subset.refl Y) (by simp) hD A
  · apply LinearMap.ext
    intro R
    simpa only [partialTrace_self, LinearMap.zero_apply] using
      partialTrace_preGen_disjoint h (Finset.Subset.refl Y) (by simp) hD R

end StationaryStates.Common
