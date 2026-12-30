import StationaryStates.Common.PartialTrace

/-!
Restriction of arbitrary finite states. The empty volume carries the
one-dimensional density matrix, even when the larger state is singular.
-/

noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Classical ComplexOrder

theorem Density.eq_of_mat {ι : Type} [Fintype ι] {ρ σ : Density ι}
    (h : ρ.mat = σ.mat) : ρ = σ := by
  cases ρ
  cases σ
  congr

variable {S : Type} [DecidableEq S] {X Y Z : Finset S} {q : ℕ}

/-- Restriction by the same linear partial trace used for general matrices. -/
def restrictState (h : X ⊆ Y) (ρ : Density (Config Y q)) : Density (Config X q) where
  mat := partialTrace h q ρ.mat
  positive := partialTrace_posSemidef h ρ.positive
  normalized := (partialTrace_trace h ρ.mat).trans ρ.normalized

theorem restrictState_pairing (h : X ⊆ Y) (ρ : Density (Config Y q)) (A : LocalObs X q) :
    ((restrictState h ρ).mat * A).trace = (ρ.mat * regionEmbed h q A).trace :=
  partialTrace_pairing h ρ.mat A

theorem restrictState_self (ρ : Density (Config X q)) :
    restrictState (Finset.Subset.refl X) ρ = ρ :=
  Density.eq_of_mat (partialTrace_self ρ.mat)

theorem restrictState_trans (h : X ⊆ Y) (g : Y ⊆ Z) (ρ : Density (Config Z q)) :
    restrictState h (restrictState g ρ) = restrictState (h.trans g) ρ :=
  Density.eq_of_mat (partialTrace_trans h g ρ.mat)

/-- The sole entry of the empty-volume marginal equals the full ordinary trace. -/
theorem partialTrace_empty (R : LocalObs Y q) :
    partialTrace (Finset.empty_subset Y) q R =
      R.trace • (1 : LocalObs (∅ : Finset S) q) := by
  letI : Unique (Config (∅ : Finset S) q) :=
    { default := emptyCfg S q
      uniq := fun _ => funext fun k => False.elim (Finset.notMem_empty _ k.property) }
  have he := partialTrace_trace (Finset.empty_subset Y) R
  rw [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply] at he
  apply Matrix.ext
  intro i j
  rw [Unique.eq_default i, Unique.eq_default j, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]
  exact he

theorem restrictState_empty (ρ : Density (Config Y q)) :
    (restrictState (Finset.empty_subset Y) ρ).mat = 1 := by
  change partialTrace _ _ _ = _
  rw [partialTrace_empty, ρ.normalized, one_smul]

end StationaryStates.Common
