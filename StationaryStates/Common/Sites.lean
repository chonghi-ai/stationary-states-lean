import StationaryStates.Common.Regions

/-!
# Boundary regions and compatibility with the one- and two-site conventions

Compare the embeddings in the same configuration basis, in both orders of
the two tensor factors. The empty-region identity does not assume q > 0.
-/

noncomputable section

namespace StationaryStates.Common

open Matrix
open scoped Classical

variable {S : Type} [DecidableEq S] {q : ℕ}

/-- The only configuration on the empty region. -/
def emptyCfg (S : Type) (q : ℕ) : Config (∅ : Finset S) q :=
  fun i => False.elim (Finset.notMem_empty i.val i.property)

/-- Every empty-region observable embeds as its sole entry times the identity. -/
theorem regionEmbed_empty (Y : Finset S) (A : LocalObs (∅ : Finset S) q) :
    regionEmbed (Finset.empty_subset Y) q A =
      A (emptyCfg S q) (emptyCfg S q) • (1 : LocalObs Y q) := by
  have hu (i : Config (∅ : Finset S) q) : i = emptyCfg S q := by
    funext k
    exact False.elim (Finset.notMem_empty k.val k.property)
  have hs : A = A (emptyCfg S q) (emptyCfg S q) • (1 : LocalObs (∅ : Finset S) q) := by
    apply Matrix.ext
    intro i j
    rw [hu i, hu j, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  exact (congrArg (regionEmbed (Finset.empty_subset Y) q) hs).trans (by rw [map_smul, map_one])

variable {x y : S}

/-- A one-site matrix at x gives the first tensor factor in the ordered pair (x,y). -/
theorem regionEmbed_atFirst (h : x ≠ y) (A : Obs (Fin q)) :
    regionEmbed (X := {x}) (Y := {x, y}) (by simp) q (singleAlgebra x q A) =
      atFirst h q A := by
  apply Matrix.ext
  intro σ τ
  let i : ↥({x, y} : Finset S) := ⟨x, by simp⟩
  let j : ↥({x, y} : Finset S) := ⟨y, by simp⟩
  have he : AgreeOff {x} σ τ ↔ σ j = τ j := by
    constructor
    · exact fun h' => h' j (by simp [j, h.symm])
    · intro h' k hk
      have hkj : k = j := by
        apply Subtype.ext
        exact Finset.mem_singleton.mp ((Finset.mem_insert.mp k.property).resolve_left
          (fun e => hk (Finset.mem_singleton.mpr e)))
      rw [hkj]
      exact h'
  rw [regionEmbed_apply]
  change (if AgreeOff {x} σ τ then A (σ i) (τ i) else 0) =
    A (σ i) (τ i) * (1 : Obs (Fin q)) (σ j) (τ j)
  simp only [Matrix.one_apply, he, mul_ite, mul_one, mul_zero]

/-- A one-site matrix at y gives the second tensor factor in the same basis. -/
theorem regionEmbed_atSecond (h : x ≠ y) (A : Obs (Fin q)) :
    regionEmbed (X := {y}) (Y := {x, y}) (by simp) q (singleAlgebra y q A) =
      atSecond h q A := by
  apply Matrix.ext
  intro σ τ
  let i : ↥({x, y} : Finset S) := ⟨x, by simp⟩
  let j : ↥({x, y} : Finset S) := ⟨y, by simp⟩
  have he : AgreeOff {y} σ τ ↔ σ i = τ i := by
    constructor
    · exact fun h' => h' i (by simp [i, h])
    · intro h' k hk
      have hki : k = i := Subtype.ext ((Finset.mem_insert.mp k.property).resolve_right hk)
      rw [hki]
      exact h'
  rw [regionEmbed_apply]
  change (if AgreeOff {y} σ τ then A (σ j) (τ j) else 0) =
    (1 : Obs (Fin q)) (σ i) (τ i) * A (σ j) (τ j)
  simp only [Matrix.one_apply, he, ite_mul, one_mul, zero_mul]

/-- The general map recovers the two distinct commuting flips from Batch 01. -/
theorem regionEmbed_separated_qubits :
    let L := regionEmbed (X := {(0 : ℤ)}) (Y := {0, 2}) (by simp) 2
      (singleAlgebra (0 : ℤ) 2 spinFlip)
    let R := regionEmbed (X := {(2 : ℤ)}) (Y := {0, 2}) (by simp) 2
      (singleAlgebra (2 : ℤ) 2 spinFlip)
    L ≠ R ∧ Commute L R := by
  have h : (0 : ℤ) ≠ 2 := by decide
  dsimp only
  rw [regionEmbed_atFirst h, regionEmbed_atSecond h]
  exact separated_qubits

end StationaryStates.Common
