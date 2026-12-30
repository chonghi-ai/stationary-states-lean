import StationaryStates.Batch04

/-! Finite sums only. The drift K is allowed to have a skew-adjoint part.
The predual acts on all matrices, with the ordinary trace as pairing. -/

noncomputable section
namespace StationaryStates.Common

open Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Drift equation for the finite jump family. No individual normalization. -/
def DriftEq (V : κ → Obs ι) (K : Obs ι) : Prop :=
  K + Kᴴ = ∑ i, (V i)ᴴ * V i

def genMap (V : κ → Obs ι) (K : Obs ι) : Obs ι →ₗ[ℂ] Obs ι :=
  krausMap V - LinearMap.mulLeft ℂ Kᴴ - LinearMap.mulRight ℂ K

def preGenMap (V : κ → Obs ι) (K : Obs ι) : Obs ι →ₗ[ℂ] Obs ι :=
  preKrausMap V - LinearMap.mulLeft ℂ K - LinearMap.mulRight ℂ Kᴴ

theorem genMap_apply (V : κ → Obs ι) (K A : Obs ι) :
    genMap V K A = krausMap V A - Kᴴ * A - A * K := rfl

theorem preGenMap_apply (V : κ → Obs ι) (K R : Obs ι) :
    preGenMap V K R = preKrausMap V R - K * R - R * Kᴴ := rfl

/-- The order of the two drift terms reverses under the trace pairing. -/
theorem genMap_dual (V : κ → Obs ι) (K : Obs ι) :
    IsTraceDual (genMap V K) (preGenMap V K) := by
  intro R A
  rw [genMap_apply, preGenMap_apply, sub_mul, sub_mul, mul_sub, mul_sub]
  simp only [Matrix.trace_sub, Matrix.mul_assoc]
  rw [krausMap_dual V R A, Matrix.trace_mul_comm K, Matrix.mul_assoc, sub_right_comm]

variable {V : κ → Obs ι} {K : Obs ι}

theorem genMap_one (hK : DriftEq V K) : genMap V K 1 = 0 := by
  rw [genMap_apply, krausMap_apply]
  simp only [Matrix.mul_one, Matrix.one_mul]
  rw [← show K + Kᴴ = ∑ i, (V i)ᴴ * V i from hK, add_sub_cancel_right, sub_self]

/-- A generator sends matrices to trace-zero matrices in the predual. -/
theorem preGenMap_trace (hK : DriftEq V K) (R : Obs ι) :
    (preGenMap V K R).trace = 0 := by
  simpa only [genMap_one hK, Matrix.mul_one, Matrix.mul_zero, Matrix.trace_zero] using
    genMap_dual V K R 1

end StationaryStates.Common
