import StationaryStates.Common.GaussIDRotation

/-! B Remark 8.5. Two trace-orthogonal bases of a common real span give
the same generator. Only the one-sided span inclusion is needed. -/
noncomputable section
namespace StationaryStates.Common
open MeasureTheory
open ProbabilityTheory Matrix
open scoped Matrix.Norms.Elementwise

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (S T : α → Obs ι) {p : ℂ} (hp : p ≠ 0)
    (hS : ∀ i j, (S i * S j).trace = if i = j then p else 0)
    (hT : ∀ i j, (T i * T j).trace = if i = j then p else 0)
    (hspan : ∀ i, T i ∈ Submodule.span ℝ (Set.range S))

omit [DecidableEq ι] in
include hS in
theorem litMix_trace (O : α → α → ℝ) (a b : α) :
    (litMix O S a * litMix O S b).trace = ((∑ i, O a i * O b i : ℝ) : ℂ) * p := by
  rw [litMix, litMix, Finset.sum_mul, Matrix.trace_sum, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp only [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, hS, smul_eq_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Complex.ofReal_mul, mul_assoc]
  rw [mul_left_comm]

omit [DecidableEq ι] in
include hp hS hT hspan in
theorem litMix_of_span :
    ∃ O : α → α → ℝ, T = litMix O S ∧
      ∀ i j, ∑ a, O a i * O a j = if i = j then 1 else 0 := by
  choose O hO using fun a => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan a)
  have h : T = litMix O S := by
    funext a
    rw [← hO, litMix]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext j k : 2
    rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  refine ⟨O, h, ?_⟩
  let M : Matrix α α ℝ := Matrix.of O
  have hM : M * Mᵀ = 1 := by
    ext i j
    change (∑ k, O i k * O j k) = (1 : Matrix α α ℝ) i j
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ hp
    rw [← litMix_trace S hS, ← h, hT, Matrix.one_apply]
    split <;> simp
  intro i j
  simpa only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    using congrArg (fun A : Matrix α α ℝ => A i j) (mul_eq_one_comm.mp hM)

include hp hS hT hspan in
theorem litPreGen_basis_invariant {b : ℝ} (hb : 0 < b) (H : Obs ι) (hH : H.IsHermitian)
    (E : ι → ℝ) (U : unitary (Obs ι))
    (hd : basisChange U H = diagonal (fun i => (E i : ℂ))) (ρ : Obs ι) :
    litPreGen b H E U T ρ = litPreGen b H E U S ρ := by
  obtain ⟨O, rfl, hO⟩ := litMix_of_span S T hp hS hT hspan
  rw [litPreGen_mix O 1 hO hb H hH E U hd, Complex.ofReal_one, one_smul]

end StationaryStates.Common
