import StationaryStates.Common.Kraus

/-! Extension by the identity and restriction in the configuration basis.
The active region and any disjoint region may both be proper subsets of Y. -/

noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Classical

variable {S κ : Type} [DecidableEq S] [Fintype κ]
  {X Y Z : Finset S} {q : ℕ} {V : κ → LocalObs X q}

/-- Each operator acts by the identity on the remaining coordinates. -/
def extendKraus (h : X ⊆ Y) (V : κ → LocalObs X q) : κ → LocalObs Y q :=
  fun i => regionEmbed h q (V i)

theorem extendKraus_complete (h : X ⊆ Y) (hV : KrausComplete V) :
    KrausComplete (extendKraus h V) := by
  unfold KrausComplete at *
  simpa only [map_sum, map_mul, ← Matrix.star_eq_conjTranspose, map_star,
    map_one, extendKraus] using congrArg (regionEmbed h q) hV

/-- On embedded observables the extended action agrees with the original action. -/
theorem krausMap_inside (h : X ⊆ Y) (V : κ → LocalObs X q) (A : LocalObs X q) :
    krausMap (extendKraus h V) (regionEmbed h q A) = regionEmbed h q (krausMap V A) := by
  simp only [krausMap_apply, extendKraus, map_sum, map_mul,
    ← Matrix.star_eq_conjTranspose, map_star]

/-- An observable on disjoint support can be moved outside the finite sum. -/
theorem krausMap_mul_disjoint (h : X ⊆ Y) (g : Z ⊆ Y) (hd : Disjoint X Z)
    (V : κ → LocalObs X q) (A : LocalObs Y q) (B : LocalObs Z q) :
    krausMap (extendKraus h V) (A * regionEmbed g q B) =
      krausMap (extendKraus h V) A * regionEmbed g q B := by
  rw [krausMap_apply, krausMap_apply, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.mul_assoc]
  exact (regionEmbed_commute h g hd (V i) B).symm.right_comm _

theorem krausMap_disjoint (h : X ⊆ Y) (g : Z ⊆ Y) (hd : Disjoint X Z)
    (hV : KrausComplete V) (B : LocalObs Z q) :
    krausMap (extendKraus h V) (regionEmbed g q B) = regionEmbed g q B := by
  simpa only [krausMap_one (extendKraus_complete h hV), Matrix.one_mul] using
    krausMap_mul_disjoint h g hd V 1 B

/-- Intertwining of the predual with ordinary partial trace on all inputs. -/
theorem partialTrace_preKraus (h : X ⊆ Y) (V : κ → LocalObs X q) (R : LocalObs Y q) :
    partialTrace h q (preKrausMap (extendKraus h V) R) =
      preKrausMap V (partialTrace h q R) := by
  apply eq_of_trace_tests
  intro A
  rw [partialTrace_pairing, krausMap_dual (extendKraus h V), krausMap_inside,
    krausMap_dual V, partialTrace_pairing]

theorem partialTrace_preKraus_disjoint (h : X ⊆ Y) (g : Z ⊆ Y) (hd : Disjoint X Z)
    (hV : KrausComplete V) (R : LocalObs Y q) :
    partialTrace g q (preKrausMap (extendKraus h V) R) = partialTrace g q R := by
  apply eq_of_trace_tests
  intro B
  rw [partialTrace_pairing, partialTrace_pairing, krausMap_dual (extendKraus h V),
    krausMap_disjoint h g hd hV]

theorem restrictState_update (h : X ⊆ Y) (hV : KrausComplete V) (ρ : Density (Config Y q)) :
    restrictState h (updateState (extendKraus_complete h hV) ρ) =
      updateState hV (restrictState h ρ) :=
  Density.eq_of_mat (partialTrace_preKraus h V ρ.mat)

theorem restrictState_update_disjoint (h : X ⊆ Y) (g : Z ⊆ Y) (hd : Disjoint X Z)
    (hV : KrausComplete V) (ρ : Density (Config Y q)) :
    restrictState g (updateState (extendKraus_complete h hV) ρ) = restrictState g ρ :=
  Density.eq_of_mat (partialTrace_preKraus_disjoint h g hd hV ρ.mat)

/-- The exact complementary marginal is fixed, even for entangled input. -/
theorem restrictState_update_complement (h : X ⊆ Y) (hV : KrausComplete V)
    (ρ : Density (Config Y q)) :
    let g : Y \ X ⊆ Y := Finset.sdiff_subset
    restrictState g (updateState (extendKraus_complete h hV) ρ) = restrictState g ρ :=
  restrictState_update_disjoint h Finset.sdiff_subset Finset.disjoint_sdiff hV ρ

/-- Full support recovers the given update on the very same volume. -/
theorem updateState_full (hV : KrausComplete V) (ρ : Density (Config X q)) :
    updateState (extendKraus_complete (Finset.Subset.refl X) hV) ρ = updateState hV ρ := by
  simpa only [restrictState_self] using restrictState_update (Finset.Subset.refl X) hV ρ

/-- An update supported on the empty set fixes the entire ambient state. -/
theorem updateState_empty {W : κ → LocalObs (∅ : Finset S) q} (hW : KrausComplete W)
    (ρ : Density (Config Y q)) :
    updateState (extendKraus_complete (Finset.empty_subset Y) hW) ρ = ρ := by
  simpa only [restrictState_self] using
    restrictState_update_disjoint (Finset.empty_subset Y) (Finset.Subset.refl Y)
      (by simp) hW ρ

end StationaryStates.Common
