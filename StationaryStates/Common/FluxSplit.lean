import StationaryStates.Common.FluxExpand
import StationaryStates.Common.FluxSquare
import StationaryStates.Common.HalfDifference

/-! The half-difference is real-linear. Separate the drift contribution
from the two equal-tilt products before taking any integral. -/

noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]


variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian)

def halfDifferenceCLM (ρ : Density ι) : Obs ι →L[ℝ] Obs ι :=
  LinearMap.toContinuousLinearMap
    { toFun := halfDifference ρ
      map_add' := by
        intro X Y
        simp only [halfDifference, add_mul, mul_add, Matrix.conjTranspose_add]
        abel
      map_smul' := by
        intro r X
        simp only [halfDifference, RingHom.id_apply, Matrix.conjTranspose_smul,
          star_trivial, smul_mul_assoc, mul_smul_comm, smul_sub] }

theorem flux_split (ρ : Density ι) (L : Obs ι) (k : ℂ) :
    let Q := CFC.sqrt ρ.mat
    k • (Lᴴ * halfDifference ρ L) + star k • (halfDifference ρ L * L) =
      halfDifferenceCLM ρ (k • (Lᴴ * L)) + star k • (L * Q * L) - k • (Lᴴ * Q * Lᴴ) := by
  change _ = halfDifference ρ _ + _ - _
  simp only [halfDifference, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, smul_sub, Matrix.mul_assoc]
  abel

end StationaryStates.Common
