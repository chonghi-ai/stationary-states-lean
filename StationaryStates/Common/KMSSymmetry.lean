import StationaryStates.Common.DetailedBalance

/-! Symmetry for the KMS pairing, including the degenerate case.
The single-jump calculation is the previously verified transition_kms. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {V : κ → Obs ι} {K : Obs ι}

theorem krausMap_kms (γ : Density ι)
    (hV : ∀ i, V i * CFC.sqrt γ.mat = CFC.sqrt γ.mat * (V i)ᴴ) :
    IsKMSAdjoint γ (krausMap V) (krausMap V) := by
  intro X Y
  simp only [krausMap, LinearMap.sum_apply, kmsForm, Matrix.conjTranspose_sum,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl (fun i _ => transition_kms γ (V i) (hV i) X Y)

/-- Each drift contribution is separately symmetric. The matrix K itself
need not be self-adjoint. -/
theorem drift_kms (γ : Density ι)
    (hK : K * CFC.sqrt γ.mat = CFC.sqrt γ.mat * Kᴴ) (X Y : Obs ι) :
    kmsForm γ X (Kᴴ * Y) = kmsForm γ (Kᴴ * X) Y ∧
    kmsForm γ X (Y * K) = kmsForm γ (X * K) Y := by
  have he := drift_sandwich _ hK Y
  unfold kmsForm
  constructor
  · rw [← he.1, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  · rw [← he.2, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Kᴴ]
    simp only [Matrix.mul_assoc]

/-- Full symmetry requires just the two coefficient relations.
The drift equation is not used. -/
theorem genMap_kms (γ : Density ι)
    (hV : ∀ i, V i * CFC.sqrt γ.mat = CFC.sqrt γ.mat * (V i)ᴴ)
    (hK : K * CFC.sqrt γ.mat = CFC.sqrt γ.mat * Kᴴ) :
    IsKMSAdjoint γ (genMap V K) (genMap V K) := by
  intro X Y
  have hj := krausMap_kms γ hV X Y
  obtain ⟨hl, hr⟩ := drift_kms γ hK X Y
  unfold kmsForm at hj hl hr
  simp only [genMap_apply, kmsForm, Matrix.conjTranspose_sub, mul_sub, sub_mul,
    Matrix.trace_sub, hj, hl, hr]

end StationaryStates.Common
