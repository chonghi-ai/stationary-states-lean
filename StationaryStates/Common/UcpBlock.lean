import StationaryStates.Batch52

/-! Flatten and unflatten an amplification. Positivity in a complex matrix
is equivalent to a block Gram factorization, with finite sums of products in the
local algebra. No norm estimate for an amplified linear map is needed. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {r ι : Type} [Fintype r] [Fintype ι]

theorem cpBlock_gram (A : r → r → Obs ι) :
    cpBlock (fun i j => ∑ k, star (A k i) * A k j) = (cpBlock A)ᴴ * cpBlock A := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [cpBlock, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.star_eq_conjTranspose]

theorem cpBlock_gram_iff (A : r → r → Obs ι) :
    (cpBlock A).PosSemidef ↔ ∃ B : r → r → Obs ι, ∀ i j, A i j = ∑ k, star (B k i) * B k j := by
  constructor
  · intro h
    classical
    letI : CStarAlgebra (Obs (r × ι)) := {}
    obtain ⟨T,hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    rw [Matrix.star_eq_conjTranspose] at hT
    let B : r → r → Obs ι := fun i j => Matrix.of fun a b => T (i,a) (j,b)
    have hB : T = cpBlock B := rfl
    rw [hB, ← cpBlock_gram] at hT
    refine ⟨B, fun i j => ?_⟩
    ext a b
    exact congrArg (fun M : Obs (r × ι) => M (i,a) (j,b)) hT
  · rintro ⟨B,hB⟩
    have h : A = fun i j => ∑ k, star (B k i) * B k j := funext fun i => funext (hB i)
    rw [h, cpBlock_gram]
    exact Matrix.posSemidef_conjTranspose_mul_self _

theorem cpBlock_hom {κ : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (φ : Obs ι →⋆ₐ[ℂ] Obs κ) (A : r → r → Obs ι) (hA : (cpBlock A).PosSemidef) :
    (cpBlock (fun i j => φ (A i j))).PosSemidef := by
  obtain ⟨B,hB⟩ := (cpBlock_gram_iff A).mp hA
  refine (cpBlock_gram_iff _).mpr ⟨fun i j => φ (B i j), fun i j => ?_⟩
  simp only [hB, map_sum, map_mul, map_star]

/-- An output block Gram factorization passes through a unital star homomorphism. -/
theorem cpBlock_positive_ambient {E : Type} [CStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] [DecidableEq ι] (φ : Obs ι →⋆ₐ[ℂ] E)
    (A : r → r → Obs ι) (hA : (cpBlock A).PosSemidef) :
    0 ≤ CStarMatrix.ofMatrix (Matrix.of fun i j => φ (A i j)) := by
  obtain ⟨B,hB⟩ := (cpBlock_gram_iff A).mp hA
  let T := CStarMatrix.ofMatrix (Matrix.of fun i j => φ (B i j))
  have h : CStarMatrix.ofMatrix (Matrix.of fun i j => φ (A i j)) = star T * T := by
    apply CStarMatrix.ext
    intro i j
    simp only [T, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
      Matrix.of_apply, hB, map_sum, map_mul, map_star]
  rw [h]
  exact star_mul_self_nonneg _

end StationaryStates.Common
