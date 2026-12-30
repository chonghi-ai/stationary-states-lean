import StationaryStates.Common.PauliFamily

/-! Adding the unit to the square trace-orthogonal family gives a
complex basis, hence the original couplings generate the full algebra. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {p : ℕ}

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

omit [DecidableEq ι] in
theorem traceOrtho_linearIndependent (T : α → Obs ι) {c : ℂ} (hc : c ≠ 0)
    (ht : ∀ i j, (T i * T j).trace = if i = j then c else 0) :
    LinearIndependent ℂ T := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  have h := congrArg (fun A : Obs ι => (A * T j).trace) hg
  simp only [Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul, ht,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    zero_mul, Matrix.trace_zero] at h
  exact (mul_eq_zero.mp h).resolve_right hc

theorem traceBasis_generate (S : α → Obs ι) {q : ℕ} (hq : 0 < q)
    (hd : Fintype.card ι = q) (ha : Fintype.card α = q^2-1)
    (hz : ∀ i, (S i).trace = 0)
    (ht : ∀ i j, (S i * S j).trace = if i = j then (q:ℂ) else 0) :
    Algebra.adjoin ℂ (Set.range S) = ⊤ := by
  let T : Option α → Obs ι := fun i => i.elim 1 S
  have hT : ∀ i j, (T i * T j).trace = if i = j then (q:ℂ) else 0 := by
    rintro (_|i) (_|j) <;> simp [T,hz,ht,Matrix.trace_one,hd]
  have hc : Fintype.card (Option α) = Module.finrank ℂ (Obs ι) := by
    rw [Fintype.card_option, ha, Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0 < q^2)),
      Module.finrank_matrix,hd,Module.finrank_self,mul_one,sq]
  have hs := (traceOrtho_linearIndependent T (by positivity) hT).span_eq_top_of_card_eq_finrank hc
  let D := Algebra.adjoin ℂ (Set.range S)
  have hle : Submodule.span ℂ (Set.range T) ≤ D.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨(_|i),rfl⟩
    · exact D.one_mem
    · exact Algebra.subset_adjoin (show T (some i) ∈ Set.range S from ⟨i,rfl⟩)
  rw [hs] at hle
  exact top_unique (fun A _ => hle Submodule.mem_top)

end StationaryStates.Common
