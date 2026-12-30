import StationaryStates.Common.UcpPower
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

/-! The comparison matrix in B §5. Operator monotonicity of the logarithm
gives positivity of the surprisal. Inversion controls its small-ratio tail. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem posDef_of_matrix_le {σ P : Obs ι} (hσ : σ.PosDef) (hle : σ ≤ P) : P.PosDef := by
  letI : CStarAlgebra (Obs ι) := {}
  exact (hσ.isStrictlyPositive.of_le hle).posDef

theorem surprisal_nonneg {σ P : Obs ι} (hσ : σ.PosDef) (hle : σ ≤ P) :
    (entropyX P σ).PosSemidef := by
  letI : CStarAlgebra (Obs ι) := {}
  exact Matrix.le_iff.mp (CFC.log_le_log hle hσ.isStrictlyPositive)

theorem matrixPower_unit (σ : Obs ι) (hσ : σ.PosDef) :
    σ * matrixPower σ (-1) = 1 ∧ matrixPower σ (-1) * σ = 1 := by
  have ha := matrixPower_add σ hσ 1 (-1)
  have hb := matrixPower_add σ hσ (-1) 1
  rw [add_neg_cancel,matrixPower_zero σ hσ,matrixPower_one σ hσ] at ha
  rw [neg_add_cancel,matrixPower_zero σ hσ,matrixPower_one σ hσ] at hb
  exact ⟨ha.symm,hb.symm⟩

theorem matrixPower_inv_order {σ P : Obs ι} (hσ : σ.PosDef) (hle : σ ≤ P) :
    matrixPower P (-1) ≤ matrixPower σ (-1) := by
  letI : CStarAlgebra (Obs ι) := {}
  have hp := posDef_of_matrix_le hσ hle
  let a : (Obs ι)ˣ := ⟨σ, matrixPower σ (-1), (matrixPower_unit σ hσ).1, (matrixPower_unit σ hσ).2⟩
  let b : (Obs ι)ˣ := ⟨P, matrixPower P (-1), (matrixPower_unit P hp).1, (matrixPower_unit P hp).2⟩
  exact CStarAlgebra.inv_le_inv (a := a) (b := b) hσ.posSemidef.nonneg hle

theorem surprisal_inverse_trace (σ : Density ι) (P : Obs ι)
    (hσ : σ.mat.PosDef) (hle : σ.mat ≤ P) :
    (matrixPower P (-1) * (σ.mat * σ.mat)).trace.re ≤ 1 := by
  have hp := Matrix.le_iff.mp (matrixPower_inv_order hσ hle)
  have hh := (Complex.nonneg_iff.mp
    (hp.mul_mul_conjTranspose_same σ.mat).trace_nonneg).1
  rw [hσ.isHermitian.eq,mul_sub,sub_mul,(matrixPower_unit _ hσ).1,one_mul,
    trace_sub,σ.normalized,Complex.sub_re,Complex.one_re] at hh
  rw [← mul_assoc,Matrix.trace_mul_cycle]
  exact sub_nonneg.mp hh

end StationaryStates.Common
