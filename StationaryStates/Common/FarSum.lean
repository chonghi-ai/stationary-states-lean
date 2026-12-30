import StationaryStates.Common.DisjointMaps

/-! A L867–874. Filter by disjointness from X, with no condition between terms. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

variable {Ω : Type} [DecidableEq Ω] {X Z Y W : Finset Ω} {q : ℕ}
variable {h : X ⊆ Y} {g : Z ⊆ Y} {k : W ⊆ Y}
variable {Q P : LocalObs Y q →ₗ[ℂ] LocalObs Y q}

variable {ι : Type} (I : Finset ι) (D : ι → Finset Ω) (hD : ∀ i, D i ⊆ Y)
variable (T : ι → LocalObs Y q →ₗ[ℂ] LocalObs Y q)
variable (hT : ∀ i ∈ I, BoxSupported (hD i) (T i)) (hQ : BoxSupported h Q)

/-- The finite sum over I outside the neighborhood of X. -/
def farSum (X : Finset Ω) : LocalObs Y q →ₗ[ℂ] LocalObs Y q :=
  ∑ i ∈ I with Disjoint X (D i), T i

theorem farSum_apply (X : Finset Ω) (A : LocalObs Y q) :
    farSum I D T X A = ∑ i ∈ I with Disjoint X (D i), T i A := by
  rw [farSum, LinearMap.sum_apply]

theorem farSum_empty (X : Finset Ω) (hn : ∀ i ∈ I, ¬ Disjoint X (D i)) (s : ℝ) :
    farSum I D T X = 0 ∧ opExp s (farSum I D T X) = LinearMap.id := by
  have he : I.filter (fun i => Disjoint X (D i)) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    exact fun hi => hn i hi.1 hi.2
  rw [farSum, he, Finset.sum_empty, opExp_of_zero]
  exact ⟨rfl, rfl⟩

include hD hT hQ

theorem farSum_commute :
    Q.comp (farSum I D T X) = (farSum I D T X).comp Q := by
  apply LinearMap.ext
  intro A
  rw [LinearMap.comp_apply, LinearMap.comp_apply, farSum_apply, farSum_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hi', hd⟩ := Finset.mem_filter.mp hi
  exact supported_commute_apply hQ (hT i hi') hd A

theorem farSum_exp_commute (s : ℝ) :
    Q.comp (opExp s (farSum I D T X)) = (opExp s (farSum I D T X)).comp Q := by
  have he := farSum_commute I D hD T hT hQ
  apply LinearMap.ext
  intro A
  exact (opExp_intertwine s _ _ Q (fun B => (DFunLike.congr_fun he B).symm) A).symm

theorem farSum_exp_kill (h1 : Q 1 = 0) (s : ℝ) (A : LocalObs (Y \ X) q) :
    Q (opExp s (farSum I D T X)
      (regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q A)) = 0 := by
  have he := DFunLike.congr_fun (farSum_exp_commute I D hD T hT hQ s)
    (regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q A)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, supported_kill hQ h1, map_zero] at he
  exact he

end StationaryStates.Common
