import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# A §2.1, B §2.1: finite observables and two disjoint factors

The basis of a region is its collection of spin configurations. For two sites we
transport the tensor factors to that basis. The trace is the ordinary matrix
trace throughout. These constructions do not require an infinite-volume algebra.
-/

noncomputable section

namespace StationaryStates.Common

open Matrix Kronecker

/-- Complex observables with a specified basis. -/
abbrev Obs (ι : Type) := Matrix ι ι ℂ

/-- Configurations on a finite region of sites, with q values at each site. -/
abbrev Config {S : Type} (Λ : Finset S) (q : ℕ) := ↥Λ → Fin q

abbrev LocalObs {S : Type} (Λ : Finset S) (q : ℕ) := Obs (Config Λ q)

section Product

variable (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Extending an observable by the identity on the second factor. -/
def leftEmbed : Obs ι →⋆ₐ[ℂ] Obs (ι × κ) where
  toFun A := A ⊗ₖ (1 : Obs κ)
  map_zero' := zero_kronecker _
  map_one' := one_kronecker_one
  map_add' A B := add_kronecker A B _
  map_mul' A B := by rw [← mul_kronecker_mul, Matrix.one_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_kronecker, one_kronecker_one]
  map_star' A := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

/-- Extending an observable by the identity on the first factor. -/
def rightEmbed : Obs κ →⋆ₐ[ℂ] Obs (ι × κ) where
  toFun B := (1 : Obs ι) ⊗ₖ B
  map_zero' := kronecker_zero _
  map_one' := one_kronecker_one
  map_add' A B := kronecker_add _ A B
  map_mul' A B := by rw [← mul_kronecker_mul, Matrix.one_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      kronecker_smul, one_kronecker_one]
  map_star' B := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

theorem leftEmbed_injective [Nonempty κ] : Function.Injective (leftEmbed ι κ) := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  intro A B h
  apply Matrix.ext
  intro i j
  simpa [leftEmbed] using congrArg (fun M : Obs (ι × κ) => M (i, k) (j, k)) h

theorem rightEmbed_injective [Nonempty ι] : Function.Injective (rightEmbed ι κ) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro A B h
  apply Matrix.ext
  intro j k
  simpa [rightEmbed] using congrArg (fun M : Obs (ι × κ) => M (i, j) (i, k)) h

theorem left_right_commute (A : Obs ι) (B : Obs κ) :
    Commute (leftEmbed ι κ A) (rightEmbed ι κ B) := by
  change A ⊗ₖ (1 : Obs κ) * (1 : Obs ι) ⊗ₖ B = (1 : Obs ι) ⊗ₖ B * A ⊗ₖ (1 : Obs κ)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul]

theorem trace_leftEmbed (A : Obs ι) :
    (leftEmbed ι κ A).trace = A.trace * (Fintype.card κ : ℂ) := by
  change (A ⊗ₖ (1 : Obs κ)).trace = _
  rw [trace_kronecker, trace_one]

theorem trace_rightEmbed (B : Obs κ) :
    (rightEmbed ι κ B).trace = (Fintype.card ι : ℂ) * B.trace := by
  change ((1 : Obs ι) ⊗ₖ B).trace = _
  rw [trace_kronecker, trace_one]

/-- Ordinary trace against a product restricts to the first factor when the
second factor has trace one. Positivity is not needed for this identity. -/
theorem product_restrict_left (ρ : Obs ι) (σ : Obs κ) (hσ : σ.trace = 1) (A : Obs ι) :
    ((ρ ⊗ₖ σ) * leftEmbed ι κ A).trace = (ρ * A).trace := by
  change ((ρ ⊗ₖ σ) * A ⊗ₖ (1 : Obs κ)).trace = _
  rw [← mul_kronecker_mul, Matrix.mul_one, trace_kronecker, hσ, mul_one]

theorem product_restrict_right (ρ : Obs ι) (σ : Obs κ) (hρ : ρ.trace = 1) (B : Obs κ) :
    ((ρ ⊗ₖ σ) * rightEmbed ι κ B).trace = (σ * B).trace := by
  change ((ρ ⊗ₖ σ) * (1 : Obs ι) ⊗ₖ B).trace = _
  rw [← mul_kronecker_mul, Matrix.mul_one, trace_kronecker, hρ, one_mul]

end Product

section Coordinates

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Transfer an observable from the coordinate basis κ to the original basis ι. -/
def fromCoords (e : ι ≃ κ) : Obs κ ≃⋆ₐ[ℂ] Obs ι :=
  StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ ℂ e.symm)
    (fun A => by rw [star_eq_conjTranspose, star_eq_conjTranspose,
      reindexAlgEquiv_apply, reindexAlgEquiv_apply, conjTranspose_reindex])

theorem trace_fromCoords (e : ι ≃ κ) (A : Obs κ) : (fromCoords e A).trace = A.trace :=
  Equiv.sum_comp e (fun i => A i i)

end Coordinates

/-- Restrict a one-site configuration to its sole value. -/
def singleCoords {S : Type} (x : S) (q : ℕ) : Config {x} q ≃ Fin q where
  toFun σ := σ ⟨x, by simp⟩
  invFun i _ := i
  left_inv σ := by
    funext i
    obtain ⟨i, hi⟩ := i
    have hi' := Finset.mem_singleton.mp hi
    subst i
    rfl
  right_inv _ := rfl

def singleAlgebra {S : Type} [DecidableEq S] (x : S) (q : ℕ) :
    Obs (Fin q) ≃⋆ₐ[ℂ] LocalObs {x} q :=
  fromCoords (singleCoords x q)

section Pair

variable {S : Type} [DecidableEq S] {x y : S} (h : x ≠ y) (q : ℕ)

/-- Two distinct sites have independently specifiable coordinates. -/
def pairCoords : Config {x, y} q ≃ Fin q × Fin q where
  toFun σ := (σ ⟨x, by simp⟩, σ ⟨y, by simp⟩)
  invFun z i := if i.val = x then z.1 else z.2
  left_inv σ := by
    funext i
    obtain ⟨i, hi⟩ := i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi <;> subst i <;> simp [Ne.symm h]
  right_inv z := by simp [Ne.symm h]

/-- Reindex the tensor basis by configurations on the actual two-site region. -/
def pairAlgebra : Obs (Fin q × Fin q) ≃⋆ₐ[ℂ] LocalObs {x, y} q :=
  fromCoords (pairCoords h q)

def atFirst : Obs (Fin q) →⋆ₐ[ℂ] LocalObs {x, y} q :=
  StarAlgHom.comp (pairAlgebra h q) (leftEmbed (Fin q) (Fin q))

def atSecond : Obs (Fin q) →⋆ₐ[ℂ] LocalObs {x, y} q :=
  StarAlgHom.comp (pairAlgebra h q) (rightEmbed (Fin q) (Fin q))

theorem atFirst_injective [NeZero q] : Function.Injective (atFirst h q) :=
  (pairAlgebra h q).injective.comp (leftEmbed_injective (Fin q) (Fin q))

theorem atSecond_injective [NeZero q] : Function.Injective (atSecond h q) :=
  (pairAlgebra h q).injective.comp (rightEmbed_injective (Fin q) (Fin q))

theorem disjoint_sites_commute (A B : Obs (Fin q)) :
    Commute (atFirst h q A) (atSecond h q B) :=
  (left_right_commute (Fin q) (Fin q) A B).map (pairAlgebra h q)

end Pair

/-- The one-qubit flip. -/
def spinFlip : Obs (Fin 2) := Matrix.of fun i j => if i = j then 0 else 1

/-- The same non-scalar observable at sites 0 and 2 of the chain gives distinct
commuting operators on the two-qubit algebra. -/
theorem separated_qubits :
    let h : (0 : ℤ) ≠ 2 := by decide
    atFirst h 2 spinFlip ≠ atSecond h 2 spinFlip ∧
      Commute (atFirst h 2 spinFlip) (atSecond h 2 spinFlip) := by
  intro h
  refine ⟨?_, disjoint_sites_commute h 2 spinFlip spinFlip⟩
  intro heq
  have eq : leftEmbed (Fin 2) (Fin 2) spinFlip = rightEmbed (Fin 2) (Fin 2) spinFlip :=
    (pairAlgebra h 2).injective heq
  have entry := congrArg (fun M : Obs (Fin 2 × Fin 2) => M (0, 0) (1, 0)) eq
  simp [leftEmbed, rightEmbed, spinFlip] at entry

end StationaryStates.Common
