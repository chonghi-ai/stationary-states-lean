import StationaryStates.Common.CPBasic

/-! A two-by-two Schur complement gives the operator-norm bound without a dimension factor. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {L : Obs ι →ₗ[ℂ] Obs ι}

theorem IsCP.two (hL : IsCP L) (A B C D : Obs ι)
    (h : (fromBlocks A B C D).PosSemidef) :
    (fromBlocks (L A) (L B) (L C) (L D)).PosSemidef := by
  let P : Bool → Bool → Obs ι := fun i j =>
    if i then (if j then D else C) else (if j then B else A)
  let f : Bool × ι → ι ⊕ ι := fun p => if p.1 then .inr p.2 else .inl p.2
  let g : ι ⊕ ι → Bool × ι := Sum.elim (fun i => (false,i)) (fun i => (true,i))
  have e : cpBlock P = (fromBlocks A B C D).submatrix f f := by
    ext ⟨i,a⟩ ⟨j,b⟩
    cases i <;> cases j <;> rfl
  have e' : fromBlocks (L A) (L B) (L C) (L D) =
      (cpBlock (fun i j => L (P i j))).submatrix g g := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [e']
  exact (hL Bool P (e.symm ▸ h.submatrix f)).submatrix g

variable [DecidableEq ι]

/-- The Schur complement of the identity tests the square of the operator norm. -/
theorem norm_sq_le_iff_block (X : Obs ι) {t : ℝ} (ht : 0 ≤ t) :
    ‖X‖ ^ 2 ≤ t ↔ (fromBlocks 1 X Xᴴ (t • (1 : Obs ι))).PosSemidef := by
  letI : CStarAlgebra (Obs ι) := {}
  letI : Invertible (1 : Obs ι) := invertibleOne
  rw [Matrix.PosDef.fromBlocks₁₁ X _ Matrix.PosDef.one, inv_one, Matrix.mul_one,
    ← Matrix.le_iff, ← Algebra.algebraMap_eq_smul_one,
    ← CStarAlgebra.norm_le_iff_le_algebraMap _ ht
      (Matrix.posSemidef_conjTranspose_mul_self X).nonneg,
    Matrix.l2_opNorm_conjTranspose_mul_self, sq]

/-- Positivity at amplification size two suffices, including for non-Hermitian inputs. -/
theorem twoPositive_norm_le (h2 : ∀ A B C D : Obs ι, (fromBlocks A B C D).PosSemidef →
    (fromBlocks (L A) (L B) (L C) (L D)).PosSemidef) (h1 : L 1 = 1) (X : Obs ι) :
    ‖L X‖ ≤ ‖X‖ := by
  have hp := h2 _ _ _ _ ((norm_sq_le_iff_block X (sq_nonneg ‖X‖)).mp le_rfl)
  have hstar := (isHermitian_fromBlocks_iff.mp hp.isHermitian).2.1
  rw [L.map_smul_of_tower, h1, ← hstar] at hp
  exact le_of_sq_le_sq ((norm_sq_le_iff_block (L X) (sq_nonneg ‖X‖)).mpr hp) (norm_nonneg X)

theorem IsCP.norm_le (hL : IsCP L) (h1 : L 1 = 1) (X : Obs ι) : ‖L X‖ ≤ ‖X‖ :=
  twoPositive_norm_le hL.two h1 X

end StationaryStates.Common
