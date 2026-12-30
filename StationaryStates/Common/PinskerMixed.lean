import StationaryStates.Common.OrbitRelative
import StationaryStates.Common.TraceDuality

/-! Mixed coordinates for two independent eigenbases. Left and right
multiplication in a trace pairing supply the two different eigenvalues. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (U V : unitary (Obs ι))

def pinskerMix (X : Obs ι) := (U : Obs ι)ᴴ * X * (V : Obs ι)

def pinskerPair (X Y : Obs ι) (i j : ι) :=
  (pinskerMix U V X i j * star (pinskerMix U V Y i j)).re

theorem pinskerPair_sum (X Y : Obs ι) :
    (X * Yᴴ).trace.re = ∑ i, ∑ j, pinskerPair U V X Y i j := by
  have he : pinskerMix U V X * (pinskerMix U V Y)ᴴ = basisChange U (X * Yᴴ) := by
    have hv : (V : Obs ι) * (V : Obs ι)ᴴ = 1 := V.property.2
    rw [pinskerMix, pinskerMix, basisChange_apply, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Obs ι), hv, Matrix.one_mul]
  rw [← basisChange_trace U, ← he]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, pinskerPair]

theorem pinskerPair_left (A : Obs ι) (x : ι → ℝ)
    (hA : basisChange U A = diagonal (fun i => (x i : ℂ))) (X Y : Obs ι) (i j : ι) :
    pinskerPair U V (A * X) Y i j = x i * pinskerPair U V X Y i j := by
  have he : pinskerMix U V (A * X) = basisChange U A * pinskerMix U V X := by
    have hu : (U : Obs ι) * (U : Obs ι)ᴴ = 1 := U.property.2
    simp only [pinskerMix, basisChange_apply, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Obs ι), hu, Matrix.one_mul]
  rw [pinskerPair, he, hA, Matrix.diagonal_mul, mul_assoc, Complex.re_ofReal_mul]
  rfl

theorem pinskerPair_right (B : Obs ι) (y : ι → ℝ)
    (hB : basisChange V B = diagonal (fun i => (y i : ℂ))) (X Y : Obs ι) (i j : ι) :
    pinskerPair U V (X * B) Y i j = y j * pinskerPair U V X Y i j := by
  have he : pinskerMix U V (X * B) = pinskerMix U V X * basisChange V B := by
    have hv : (V : Obs ι) * (V : Obs ι)ᴴ = 1 := V.property.2
    simp only [pinskerMix, basisChange_apply, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V : Obs ι), hv, Matrix.one_mul]
  rw [pinskerPair, he, hB, Matrix.mul_diagonal, mul_comm _ (y j : ℂ), mul_assoc,
    Complex.re_ofReal_mul]
  rfl

end StationaryStates.Common
