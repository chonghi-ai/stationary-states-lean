import StationaryStates.Batch52

/-! Compatible maps on nested matrix boxes descend to the local algebra. -/

noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {d q : ℕ} {E : Type} [CStarAlgebra E]
    (ι : ∀ n : ℕ, LocalObs (latticeBox d n) q →⋆ₐ[ℂ] E)
    (hiso : ∀ n A, ‖ι n A‖ = ‖A‖)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      ι n (regionEmbed (latticeBox_mono h) q A) = ι m A)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ∀ n : ℕ, LocalObs (latticeBox d n) q →L[ℂ] F)
    (hf : ∀ {m n : ℕ} (h : m ≤ n) (A : LocalObs (latticeBox d m) q),
      f n (regionEmbed (latticeBox_mono h) q A) = f m A)

/-- The algebraic union as an actual complex vector subspace. -/
def boxLocalSpace : Submodule ℂ E where
  carrier := ⋃ n : ℕ, Set.range (ι n)
  zero_mem' := Set.mem_iUnion.mpr ⟨0, 0, map_zero (ι 0)⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨m, A, rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, B, rfl⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨max m n,
      regionEmbed (latticeBox_mono (le_max_left m n)) q A +
      regionEmbed (latticeBox_mono (le_max_right m n)) q B, ?_⟩
    rw [map_add, hcomp (le_max_left m n), hcomp (le_max_right m n)]
  smul_mem' := by
    intro z x hx
    obtain ⟨n, A, rfl⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n, z • A, map_smul (ι n) z A⟩

theorem boxLocalSpace_repr (x : boxLocalSpace ι hcomp) :
    ∃ n A, ι n A = (x : E) :=
  Set.mem_iUnion.mp x.property

theorem boxLocalSpace_pair (x y : boxLocalSpace ι hcomp) :
    ∃ n A B, ι n A = (x : E) ∧ ι n B = (y : E) := by
  obtain ⟨m, A, hA⟩ := boxLocalSpace_repr ι hcomp x
  obtain ⟨n, B, hB⟩ := boxLocalSpace_repr ι hcomp y
  exact ⟨max m n, _, _, (hcomp (le_max_left m n) A).trans hA,
    (hcomp (le_max_right m n) B).trans hB⟩

include hiso hcomp hf in
theorem boxFamily_coherent {m n : ℕ} {A : LocalObs (latticeBox d m) q}
    {B : LocalObs (latticeBox d n) q} (he : ι m A = ι n B) : f m A = f n B := by
  have hinj : Function.Injective (ι (max m n)) := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    apply norm_eq_zero.mp
    rw [← hiso, hX, norm_zero]
  have h : regionEmbed (latticeBox_mono (le_max_left m n)) q A =
      regionEmbed (latticeBox_mono (le_max_right m n)) q B :=
    hinj ((hcomp (le_max_left m n) A).trans (he.trans (hcomp (le_max_right m n) B).symm))
  rw [← hf (le_max_left m n), ← hf (le_max_right m n) B, h]

include hiso hf in
theorem boxFamily_descends (x : boxLocalSpace ι hcomp) :
    ∃ y : F, ∀ n A, ι n A = (x : E) → f n A = y := by
  obtain ⟨m, B, hB⟩ := boxLocalSpace_repr ι hcomp x
  exact ⟨f m B, fun _ _ hA => boxFamily_coherent ι hiso hcomp f hf (hA.trans hB.symm)⟩

def boxFamilyValue (x : boxLocalSpace ι hcomp) : F :=
  (boxFamily_descends ι hiso hcomp f hf x).choose

theorem boxFamilyValue_eq (x : boxLocalSpace ι hcomp) {n : ℕ}
    {A : LocalObs (latticeBox d n) q} (he : ι n A = (x : E)) :
    boxFamilyValue ι hiso hcomp f hf x = f n A :=
  ((boxFamily_descends ι hiso hcomp f hf x).choose_spec n A he).symm

def boxFamilyLinear : boxLocalSpace ι hcomp →ₗ[ℂ] F where
  toFun := boxFamilyValue ι hiso hcomp f hf
  map_add' := by
    intro x y
    obtain ⟨n, A, B, ha, hb⟩ := boxLocalSpace_pair ι hcomp x y
    have h : ι n (A+B) = ((x+y : boxLocalSpace ι hcomp) : E) := by
      rw [map_add, ha, hb]
      rfl
    rw [boxFamilyValue_eq ι hiso hcomp f hf _ h, map_add,
      boxFamilyValue_eq ι hiso hcomp f hf _ ha,
      boxFamilyValue_eq ι hiso hcomp f hf _ hb]
  map_smul' := by
    intro z x
    obtain ⟨n, A, ha⟩ := boxLocalSpace_repr ι hcomp x
    have h : ι n (z • A) = ((z • x : boxLocalSpace ι hcomp) : E) := by
      rw [map_smul, ha]
      rfl
    rw [boxFamilyValue_eq ι hiso hcomp f hf _ h, map_smul,
      boxFamilyValue_eq ι hiso hcomp f hf _ ha]
    rfl

end StationaryStates.Common
