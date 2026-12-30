import StationaryStates.Common.GaussIDSites

/-! B Remark 8.5. A real matrix of coefficients with scalar column Gram
matrix. The two quadratic contractions are computed before integration. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory
open ProbabilityTheory Matrix
open scoped Matrix.Norms.Elementwise

variable {ι α δ : Type} [Fintype α] [DecidableEq α] [Fintype δ]
    (O : δ → α → ℝ) (r : ℝ)
    (hO : ∀ i j, ∑ a, O a i * O a j = if i = j then r else 0)

def litMix (O : δ → α → ℝ) (S : α → Obs ι) (a : δ) : Obs ι :=
  ∑ i, (O a i : ℂ) • S i

include hO in
theorem litMix_quadratic (B : α → α → Obs ι) :
    (∑ a, ∑ i, ∑ j, ((O a i * O a j : ℝ) : ℂ) • B i j) =
      (r : ℂ) • ∑ i, B i i := by
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Complex.ofReal_sum, hO, apply_ite Complex.ofReal,
    Complex.ofReal_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable [Fintype ι]

include hO in
theorem litMix_transition (S : α → Obs ι) (ρ : Obs ι) :
    (∑ a, litMix O S a * ρ * (litMix O S a)ᴴ) =
      (r : ℂ) • ∑ i, S i * ρ * (S i)ᴴ := by
  rw [← litMix_quadratic O r hO (fun i j => S i * ρ * (S j)ᴴ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [litMix, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_mul]

include hO in
theorem litMix_square (S : α → Obs ι) :
    (∑ a, (litMix O S a)ᴴ * litMix O S a) =
      (r : ℂ) • ∑ i, (S i)ᴴ * S i := by
  rw [← litMix_quadratic O r hO (fun i j => (S i)ᴴ * S j)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [litMix, Matrix.conjTranspose_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_mul]

end StationaryStates.Common
