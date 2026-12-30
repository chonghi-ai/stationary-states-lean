import StationaryStates.Common.IsingPerm

/-! Spin values and single-coordinate flips. Zero encodes +1 and
one encodes −1. The same definitions work for finite restrictions
and full spin configurations. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

def isingSign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem isingSign_square (i : Fin 2) : isingSign i * isingSign i = 1 := by
  unfold isingSign
  split <;> norm_num

theorem isingSign_flip (i : Fin 2) : isingSign (1-i) = -isingSign i := by
  fin_cases i <;> norm_num [isingSign]

theorem isingBit_ne (i j : Fin 2) : i ≠ j ↔ i = 1-j := by
  fin_cases i <;> fin_cases j <;> decide

def isingFlip {S : Type} [DecidableEq S] (x : S) (σ : S → Fin 2) : S → Fin 2 :=
  fun y => if y = x then 1-σ y else σ y

theorem isingFlip_self {S : Type} [DecidableEq S] (x : S) :
    Function.Involutive (isingFlip x) := by
  intro σ
  funext y
  simp only [isingFlip]
  split <;> simp

theorem isingFlip_iff {S : Type} [DecidableEq S] {Y : Finset S}
    (x : ↥Y) (σ τ : Config Y 2) :
    σ = isingFlip x τ ↔ AgreeOff {x.val} σ τ ∧ σ x ≠ τ x := by
  constructor
  · rintro rfl
    refine ⟨fun i hi => ?_, ?_⟩
    · have hn : i ≠ x := fun h => hi (h ▸ Finset.mem_singleton_self _)
      simp [isingFlip, hn]
    · simp [isingBit_ne, isingFlip]
  · rintro ⟨ha,hn⟩
    funext i
    by_cases hi : i = x
    · subst i
      exact (isingBit_ne _ _).mp hn |>.trans (by simp [isingFlip])
    · rw [isingFlip, if_neg hi]
      exact ha i (fun hx => hi (Subtype.ext (Finset.mem_singleton.mp hx)))

theorem isingAgree_eq_iff {S : Type} [DecidableEq S] {Y : Finset S}
    (x : ↥Y) {σ τ : Config Y 2} (ha : AgreeOff {x.val} σ τ) :
    σ = τ ↔ σ x = τ x := by
  refine ⟨fun h => congrFun h _, fun he => ?_⟩
  funext i
  by_cases hi : i = x
  · exact hi.symm ▸ he
  · exact ha i (fun hx => hi (Subtype.ext (Finset.mem_singleton.mp hx)))

end StationaryStates.Common
