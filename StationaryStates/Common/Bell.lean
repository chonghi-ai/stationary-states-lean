import StationaryStates.Batch02

/-! A non-product pure state with both one-qubit marginals maximally mixed.
Use the unnormalized ket and put the factor one half in the density matrix. -/

noncomputable section

namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

/-- The ket |00⟩ + |11⟩. -/
def bellKet (i : Fin 2 × Fin 2) : ℂ := if i.1 = i.2 then 1 else 0

/-- The Bell projector, normalized using ordinary trace. -/
def bell : Density (Fin 2 × Fin 2) where
  mat := (2 : ℝ)⁻¹ • vecMulVec bellKet (star bellKet)
  positive := (posSemidef_vecMulVec_self_star bellKet).smul (inv_nonneg.mpr (by norm_num))
  normalized := by
    norm_num [trace_smul, trace_vecMulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, bellKet, Complex.real_smul]

/-- Purity in the sense of rank one. The trace rules out the zero matrix. -/
theorem bell_rank_one : bell.mat.rank = 1 := by
  apply le_antisymm
  · change ((2 : ℝ)⁻¹ • vecMulVec bellKet (star bellKet)).rank ≤ 1
    rw [← smul_vecMulVec]
    exact rank_vecMulVec_le _ _
  · apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hz
    have hmat : bell.mat = 0 := Matrix.toLin'.injective (hz.trans Matrix.mulVecLin_zero.symm)
    have hn := bell.normalized
    rw [hmat, trace_zero] at hn
    exact zero_ne_one hn

/-- The diagonal of every tensor product factors. The Bell diagonal violates
the resulting 2-by-2 determinant identity. -/
theorem bell_not_tensor (ρ σ : Density (Fin 2)) : bell ≠ ρ.tensor σ := by
  intro h
  have hd : bell.mat (0, 0) (0, 0) * bell.mat (1, 1) (1, 1) =
      bell.mat (0, 1) (0, 1) * bell.mat (1, 0) (1, 0) := by
    rw [h]
    change ρ.mat 0 0 * σ.mat 0 0 * (ρ.mat 1 1 * σ.mat 1 1) =
      ρ.mat 0 0 * σ.mat 1 1 * (ρ.mat 1 1 * σ.mat 0 0)
    ac_rfl
  norm_num [bell, bellKet, vecMulVec, Complex.real_smul] at hd

/-- Test both factors against arbitrary complex matrices, including off-diagonal entries. -/
theorem bell_pairing (A B : Obs (Fin 2)) :
    (bell.mat * leftEmbed (Fin 2) (Fin 2) A).trace = ((mixed (Fin 2)).mat * A).trace ∧
    (bell.mat * rightEmbed (Fin 2) (Fin 2) B).trace = ((mixed (Fin 2)).mat * B).trace := by
  constructor <;>
    simp [bell, mixed, bellKet, vecMulVec, leftEmbed, rightEmbed, trace, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, Complex.real_smul]

end StationaryStates.Common
