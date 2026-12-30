import StationaryStates.Batch52

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.Elementwise
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open MeasureTheory

def halfDifference (ρ : Density ι) (L : Obs ι) : Obs ι :=
  L * CFC.sqrt ρ.mat - CFC.sqrt ρ.mat * Lᴴ

def halfJump (ρ : Density ι) (L : Obs ι) : Obs ι :=
  let Q := CFC.sqrt ρ.mat
  let D := halfDifference ρ L
  D * Dᴴ + D * L * Q + Q * Lᴴ * Dᴴ

theorem halfDifference_skew (ρ : Density ι) (L : Obs ι) :
    (halfDifference ρ L)ᴴ = -halfDifference ρ L := by
  rw [halfDifference,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,conjTranspose_conjTranspose,neg_sub]

theorem halfJump_eq (ρ : Density ι) (L : Obs ι) :
    halfJump ρ L =
      L * ρ.mat * Lᴴ - CFC.sqrt ρ.mat * (Lᴴ * L) * CFC.sqrt ρ.mat := by
  let Q := CFC.sqrt ρ.mat
  have h : Q * Q = ρ.mat := CFC.sqrt_mul_sqrt_self ρ.mat ρ.positive.nonneg
  have he : L * ρ.mat * Lᴴ = L * (Q*Q) * Lᴴ := by rw [h]
  simp only [halfJump, halfDifference_skew]
  unfold halfDifference
  rw [he]
  unfold Q
  noncomm_ring

theorem halfDrift_eq (ρ : Density ι) (K : Obs ι) :
    K * ρ.mat + ρ.mat * Kᴴ =
      CFC.sqrt ρ.mat * (K + Kᴴ) * CFC.sqrt ρ.mat +
        halfDifference ρ K * CFC.sqrt ρ.mat - CFC.sqrt ρ.mat * halfDifference ρ K := by
  let Q := CFC.sqrt ρ.mat
  have h : Q * Q = ρ.mat := CFC.sqrt_mul_sqrt_self ρ.mat ρ.positive.nonneg
  have he : K * ρ.mat + ρ.mat * Kᴴ = K * (Q*Q) + (Q*Q) * Kᴴ := by rw [h]
  rw [he,halfDifference]
  unfold Q
  noncomm_ring

end StationaryStates.Common
