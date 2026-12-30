import StationaryStates.Common.OrbitState
import StationaryStates.Common.UcpPredual

/-! Local density matrices, defined by matrix units on any finite region.
The trace pairing is unnormalized and hypotheses on the state are exactly
normalization and positivity. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {d q : ℕ} [NeZero q]

def localStateMatrix (ν : QuasiLocal d q →L[ℂ] ℂ) (Y : Finset (Fin d → ℤ)) : LocalObs Y q :=
  Matrix.of fun i j => ν (regionToAmbient (quasiInclusion d q) Y (Matrix.single j i 1))

theorem localStateMatrix_pair (ν : QuasiLocal d q →L[ℂ] ℂ)
    (Y : Finset (Fin d → ℤ)) (A : LocalObs Y q) :
    (localStateMatrix ν Y * A).trace = ν (regionToAmbient (quasiInclusion d q) Y A) := by
  rw [Matrix.matrix_eq_sum_single A]
  simp only [Matrix.mul_sum, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_mul_single, localStateMatrix, Matrix.of_apply]
  have he : Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

variable {ν : QuasiLocal d q →L[ℂ] ℂ} (hν : QuasiState ν)

include hν in
theorem QuasiState.local_positive (Y : Finset (Fin d → ℤ)) : (localStateMatrix ν Y).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · apply Matrix.ext
    intro i j
    rw [Matrix.conjTranspose_apply, localStateMatrix, Matrix.of_apply, Matrix.of_apply,
      ← hν.map_star, ← StarHomClass.map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
  · intro x
    let B : LocalObs Y q := vecMulVec x (star x)
    have hp : 0 ≤ B := (posSemidef_vecMulVec_self_star x).nonneg
    have hz : 0 ≤ ν (regionToAmbient (quasiInclusion d q) Y B) := by
      obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
      rw [hC,map_mul,StarHomClass.map_star]
      exact hν.2 _
    rw [← localStateMatrix_pair, show B = vecMulVec x (star x) from rfl,
      Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm] at hz
    exact hz

def QuasiState.density (h : QuasiState ν) (Y : Finset (Fin d → ℤ)) : Density (Config Y q) where
  mat := localStateMatrix ν Y
  positive := h.local_positive Y
  normalized := by
    have hp := localStateMatrix_pair ν Y 1
    rwa [Matrix.mul_one,map_one,h.1] at hp

include hν in
theorem QuasiState.density_pair (Y : Finset (Fin d → ℤ)) (A : LocalObs Y q) :
    ((hν.density Y).mat * A).trace = ν (regionToAmbient (quasiInclusion d q) Y A) :=
  localStateMatrix_pair ν Y A

end StationaryStates.Common
