import StationaryStates.Batch10

/-! Algebra before Gaussian averaging. An arbitrary drift leaves a correction
term involving the value of the time slice on the identity. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]

/-- No relation between K and V is needed if the unit term is retained. -/
theorem genMap_corrected_defect (V : α → Obs ι) (K A : Obs ι) :
    genMap V K (Aᴴ * A) - (genMap V K A)ᴴ * A - Aᴴ * genMap V K A +
      Aᴴ * genMap V K 1 * A =
      ∑ a, (A * V a - V a * A)ᴴ * (A * V a - V a * A) := by
  calc
    _ = krausMap V (Aᴴ * A) - (krausMap V A)ᴴ * A - Aᴴ * krausMap V A +
        Aᴴ * krausMap V 1 * A := by
      simp only [genMap_apply, Matrix.mul_one, Matrix.one_mul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        sub_mul, mul_sub, Matrix.mul_assoc]
      abel
    _ = _ := by
      simp only [krausMap_apply, Matrix.mul_one, Matrix.conjTranspose_sum,
        Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, sub_mul, mul_sub, Matrix.mul_assoc]
      abel

end StationaryStates.Common
