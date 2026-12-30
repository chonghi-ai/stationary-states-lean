import StationaryStates.Batch02

/-!
Ordinary partial trace on configuration matrices. We sum principal blocks
over the complement, with no division by its dimension. Positivity and
normalization are conclusions for the resulting marginal.
-/

noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Classical ComplexOrder

/-- Ordinary trace pairing separates arbitrary complex matrices, including
off-diagonal entries. The matrix unit has transposed indices. -/
theorem eq_of_trace_tests {ι : Type} [Fintype ι] {R T : Obs ι}
    (h : ∀ A : Obs ι, (R * A).trace = (T * A).trace) : R = T := by
  apply Matrix.ext
  intro i j
  simpa [Matrix.trace_mul_single] using h (Matrix.single j i 1)

/-- A block sum, tested on the first tensor factor in product coordinates. -/
theorem trace_blocks_pair {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (R : Obs (ι × κ)) (A : Obs ι) :
    ((∑ b : κ, R.submatrix (fun i => (i,b)) (fun j => (j,b))) * A).trace =
      (R * leftEmbed ι κ A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.submatrix_apply, Finset.sum_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [leftEmbed, Matrix.one_apply]

variable {S : Type} [DecidableEq S] {X Y Z : Finset S} {q : ℕ}

/-- Sum all principal blocks with fixed outside configuration, in the
original basis of the larger region. -/
def partialTrace (h : X ⊆ Y) (q : ℕ) : LocalObs Y q →ₗ[ℂ] LocalObs X q where
  toFun R := ∑ b : Config (Y \ X) q, R.submatrix
    (fun i => (splitCfg h q).symm (i,b)) (fun j => (splitCfg h q).symm (j,b))
  map_add' R T := by
    simp only [Matrix.submatrix_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c R := by
    simp only [RingHom.id_apply, Matrix.submatrix_smul, Pi.smul_apply, Finset.smul_sum]

theorem partialTrace_apply (h : X ⊆ Y) (R : LocalObs Y q) (i j : Config X q) :
    partialTrace h q R i j =
      ∑ b : Config (Y \ X) q, R ((splitCfg h q).symm (i,b)) ((splitCfg h q).symm (j,b)) := by
  simp [partialTrace, Matrix.sum_apply]

theorem partialTrace_posSemidef (h : X ⊆ Y) {R : LocalObs Y q} (hR : R.PosSemidef) :
    (partialTrace h q R).PosSemidef := by
  exact Matrix.posSemidef_sum _ (fun _ _ => hR.submatrix _)

/-- Trace duality for all matrices. Neither variable needs to be self-adjoint. -/
theorem partialTrace_pairing (h : X ⊆ Y) (R : LocalObs Y q) (A : LocalObs X q) :
    (partialTrace h q R * A).trace = (R * regionEmbed h q A).trace := by
  let e := splitCfg h q
  let L := leftEmbed (Config X q) (Config (Y \ X) q) A
  calc
    _ = ((fromCoords e).symm R * L).trace := trace_blocks_pair ((fromCoords e).symm R) A
    _ = _ := by
      rw [← trace_fromCoords e ((fromCoords e).symm R * L), map_mul,
        StarAlgEquiv.apply_symm_apply]
      rfl

theorem partialTrace_trace (h : X ⊆ Y) (R : LocalObs Y q) :
    (partialTrace h q R).trace = R.trace := by
  simpa only [map_one, Matrix.mul_one] using partialTrace_pairing h R 1

theorem partialTrace_self (R : LocalObs X q) :
    partialTrace (Finset.Subset.refl X) q R = R := by
  apply eq_of_trace_tests
  intro A
  rw [partialTrace_pairing, regionEmbed_self]

theorem partialTrace_trans (h : X ⊆ Y) (g : Y ⊆ Z) (R : LocalObs Z q) :
    partialTrace h q (partialTrace g q R) = partialTrace (h.trans g) q R := by
  apply eq_of_trace_tests
  intro A
  rw [partialTrace_pairing, partialTrace_pairing, partialTrace_pairing, regionEmbed_trans]

end StationaryStates.Common
