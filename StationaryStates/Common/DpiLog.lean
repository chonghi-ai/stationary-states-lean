import StationaryStates.Common.UcpPower

/-! Functional calculus under a unital inclusion and a positive change
of normalization. This applies to both exterior lifts and surprisal. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cfcLog_smul (A : Obs ι) (hA : A.PosDef) (r : ℝ) (hr : 0 < r) :
    cfc Real.log (r • A) = Real.log r • (1 : Obs ι) + cfc Real.log A := by
  let U := hA.isHermitian.eigenvectorUnitary
  let e := hA.isHermitian.eigenvalues
  have hh : (r • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.isHermitian.eq]
  have hd : basisChange U (r • A) = diagonal (fun i => ((r * e i : ℝ) : ℂ)) := by
    rw [← Complex.coe_smul, map_smul, box_diagonal A hA.isHermitian]
    ext i j : 2
    simp [diagonal_apply, e, mul_ite]
  apply (basisChange U).injective
  change basisChange U _ = basisChange U _
  rw [matrixCfc_diagonal _ hh Real.log U _ hd, map_add, ← Complex.coe_smul, map_smul, map_one,
    matrixCfc_basis A hA.isHermitian Real.log]
  ext i j : 2
  by_cases hij : i = j
  · subst j
    simp [Real.log_mul hr.ne' (hA.eigenvalues_pos i).ne', e]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

theorem cfcLog_embed {κ : Type} [Fintype κ] [DecidableEq κ]
    (j : Obs ι →⋆ₐ[ℂ] Obs κ) (A : Obs ι) (hA : A.IsHermitian) :
    cfc Real.log (j A) = j (cfc Real.log A) := by
  have hj : IsSelfAdjoint (j A) := hA.isSelfAdjoint.map j
  exact (j.map_cfc Real.log A (A.finite_real_spectrum.continuousOn _)
    j.toAlgHom.toLinearMap.continuous_of_finiteDimensional hA hj).symm

theorem cfcLog_embed_smul {κ : Type} [Fintype κ] [DecidableEq κ]
    (j : Obs ι →⋆ₐ[ℂ] Obs κ) (A : Obs ι) (hA : A.PosDef) (r : ℝ) (hr : 0 < r) :
    cfc Real.log (r • j A) = Real.log r • (1 : Obs κ) + j (cfc Real.log A) := by
  have hh : (r • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.isHermitian.eq]
  rw [← Complex.coe_smul, ← map_smul, Complex.coe_smul, cfcLog_embed j _ hh,
    cfcLog_smul A hA r hr, map_add, ← Complex.coe_smul, map_smul, map_one, Complex.coe_smul]

end StationaryStates.Common
