import StationaryStates.Common.BoxClock
import StationaryStates.Common.ClockSpectrum

/-! The clock generator on the finite matrix algebra and its ordinary trace predual. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (hκ : 0 < κ) (H : Obs ι) (hH : H.IsHermitian) (S : α → Obs ι) (θ : ℝ)

theorem clockDiff_dual :
    IsTraceDual (clockDiff β κ hκ H hH S θ) (clockPreDiff β κ hκ H hH S θ) := by
  intro ρ A
  simp only [clockDiff, clockPreDiff, LinearMap.sub_apply, LinearMap.id_apply,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, clockUpdate_dual β κ hκ H hH S θ ρ A]

theorem clockDiff_one : clockDiff β κ hκ H hH S θ 1 = 0 := by
  rw [clockDiff, LinearMap.sub_apply, LinearMap.id_apply, clockUpdate_one, sub_self]

variable [Nonempty ι] (hS : ∀ a, (S a).IsHermitian)
include hS

theorem clockPreDiff_stationary :
    clockPreDiff β κ hκ H hH S θ (boxGibbs β H hH).mat = 0 := by
  rw [clockPreDiff, LinearMap.sub_apply, LinearMap.id_apply,
    clockPreUpdate_stationary β κ hκ H hH S θ hS, sub_self]

theorem clockPreDiff_sandwich (X : Obs ι) :
    let Q := CFC.sqrt (boxGibbs β H hH).mat
    clockPreDiff β κ hκ H hH S θ (Q * X * Q) = Q * clockDiff β κ hκ H hH S θ X * Q := by
  dsimp only
  rw [clockDiff, clockPreDiff, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.sub_apply, LinearMap.id_apply, clockPreUpdate_sandwich β κ hκ H hH S θ hS,
    Matrix.mul_sub, Matrix.sub_mul]

theorem clockDiff_kms :
    IsKMSAdjoint (boxGibbs β H hH) (clockDiff β κ hκ H hH S θ) (clockDiff β κ hκ H hH S θ) := by
  intro A B
  have he := clockUpdate_kms β κ hκ H hH S θ hS A B
  unfold kmsForm at he ⊢
  simp only [clockDiff, LinearMap.sub_apply, LinearMap.id_apply, Matrix.conjTranspose_sub,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, he]

/-- The real part follows from the spectrum of the generator and the actual
exponential action. KMS symmetry supplies the imaginary part. -/
theorem clockDiff_kms_nonpos (hθ : 0 ≤ θ) (A : Obs ι) :
    kmsForm (boxGibbs β H hH) A (clockDiff β κ hκ H hH S θ A) ≤ 0 := by
  let γ := boxGibbs β H hH
  let L := timeGen β κ hκ H hH S
  obtain ⟨p, hp⟩ := boxKMS_inner β H hH
  refine Complex.nonpos_iff.mpr ⟨?_, ?_⟩
  · rw [← hp]
    refine core_clock_nonpos p L (opExp θ L) θ hθ ?_ ?_ (opExp_eigen θ L) A
    · intro X Y
      rw [hp, hp]
      exact timeGen_kms β κ hκ H hH S hS X Y
    · intro X
      rw [hp]
      exact (Complex.nonpos_iff.mp (timeGen_kms_nonpos β κ hκ H hH S hS X)).1
  · apply Complex.conj_eq_iff_im.mp
    exact (kmsForm_conj γ A _).trans (clockDiff_kms β κ hκ H hH S θ hS A A).symm

end StationaryStates.Common
