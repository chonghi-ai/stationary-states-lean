import StationaryStates.Batch05

/-! The finite jump version of the intertwining identity in A, Lemma 3.1.
No division by the reference state is involved. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {V : κ → Obs ι} {K : Obs ι}

/-- Move both copies of S through the finite jump sum, one term at a time. -/
theorem preKrausMap_sandwich (S : Obs ι) (hV : ∀ i, V i * S = S * (V i)ᴴ)
    (A : Obs ι) :
    preKrausMap V (S * A * S) = S * krausMap V A * S := by
  rw [preKrausMap_apply, krausMap_apply, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (V i * S) * A * (S * (V i)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = (S * (V i)ᴴ) * A * (V i * S) := by rw [hV i]
    _ = _ := by simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- An arbitrary drift satisfying the intertwining relation moves through the
sandwich in both directions. Its Hermitian part is not specified here. -/
theorem drift_sandwich (S : Obs ι) (hK : K * S = S * Kᴴ) (A : Obs ι) :
    K * (S * A * S) = S * (Kᴴ * A) * S ∧
    S * A * S * Kᴴ = S * (A * K) * S := by
  constructor
  · simp only [← Matrix.mul_assoc, hK]
  · simp only [Matrix.mul_assoc, hK]

/-- Trace predual intertwined with the observable generator by the actual CFC
square root of a density. No drift normalization or strict positivity. -/
theorem preGenMap_sandwich (γ : Density ι)
    (hV : ∀ i, V i * CFC.sqrt γ.mat = CFC.sqrt γ.mat * (V i)ᴴ)
    (hK : K * CFC.sqrt γ.mat = CFC.sqrt γ.mat * Kᴴ) (A : Obs ι) :
    preGenMap V K (CFC.sqrt γ.mat * A * CFC.sqrt γ.mat) =
      CFC.sqrt γ.mat * genMap V K A * CFC.sqrt γ.mat := by
  rw [preGenMap_apply, genMap_apply, preKrausMap_sandwich _ hV,
    (drift_sandwich _ hK A).1, (drift_sandwich _ hK A).2]
  simp only [mul_sub, sub_mul]

/-- The drift equation enters only when the generator is evaluated at one. -/
theorem preGenMap_stationary (γ : Density ι)
    (hV : ∀ i, V i * CFC.sqrt γ.mat = CFC.sqrt γ.mat * (V i)ᴴ)
    (hK : K * CFC.sqrt γ.mat = CFC.sqrt γ.mat * Kᴴ) (hd : DriftEq V K) :
    preGenMap V K γ.mat = 0 := by
  have e := preGenMap_sandwich γ hV hK 1
  rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self γ.mat γ.positive.nonneg, genMap_one hd,
    Matrix.mul_zero, Matrix.zero_mul] at e
  exact e

end StationaryStates.Common
