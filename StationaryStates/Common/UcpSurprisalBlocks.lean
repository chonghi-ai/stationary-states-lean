import StationaryStates.Common.UcpSurprisalPinch

/-! Compare a bipartite matrix with its unnormalized ordinary partial trace.
All arguments here also apply to matrices of deficient rank. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def blockTrace (R : Obs (ι × κ)) : Obs ι :=
  ∑ b : κ, R.submatrix (fun i => (i,b)) (fun j => (j,b))

theorem blockTrace_eq (R : Obs (ι × κ)) :
    leftEmbed ι κ (blockTrace R) =
      ∑ a : κ, ∑ b : κ, blockUnit ι a b * R * (blockUnit ι a b)ᴴ := by
  ext ⟨i,u⟩ ⟨j,v⟩ : 2
  simp only [leftEmbed,StarAlgHom.coe_mk,
    Matrix.kronecker_apply,Matrix.one_apply,blockTrace,Matrix.sum_apply,
    Matrix.submatrix_apply,blockUnit_pair_entry,ite_and,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,mul_ite,mul_one,mul_zero]

theorem blockTrace_trace (R : Obs (ι × κ)) :
    (blockTrace R).trace = R.trace := by
  simpa only [blockTrace,map_one,mul_one] using trace_blocks_pair R 1

theorem blockTrace_le (R : Obs (ι × κ)) (hR : R.PosSemidef) :
    R ≤ (Fintype.card κ : ℝ) • leftEmbed ι κ (blockTrace R) := by
  refine (pinching_le R hR (fun a : κ => blockUnit ι a a) blockUnit_sum).trans ?_
  rw [blockTrace_eq]
  refine smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  exact Finset.single_le_sum (fun b _ =>
    (hR.mul_mul_conjTranspose_same (blockUnit ι a b)).nonneg) (Finset.mem_univ a)

variable {δ : Type} [Fintype δ] [DecidableEq δ]

theorem blockTrace_coords_le (e : δ ≃ ι × κ) (R : Obs δ) (hR : R.PosSemidef) :
    R ≤ (Fintype.card κ : ℝ) •
      fromCoords e (leftEmbed ι κ (blockTrace ((fromCoords e).symm R))) := by
  have hi : ((fromCoords e).symm R).PosSemidef := hR.submatrix e.symm
  have h := Matrix.le_iff.mp (blockTrace_le _ hi)
  have hp : (fromCoords e ((Fintype.card κ : ℝ) • leftEmbed ι κ
      (blockTrace ((fromCoords e).symm R)) - (fromCoords e).symm R)).PosSemidef := h.submatrix e
  rw [map_sub,StarAlgEquiv.apply_symm_apply,← Complex.coe_smul,map_smul,Complex.coe_smul] at hp
  exact Matrix.le_iff.mpr hp

end StationaryStates.Common
