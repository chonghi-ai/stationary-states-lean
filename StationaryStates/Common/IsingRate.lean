import StationaryStates.Batch52

/-! A Lemma 9.3. Exactly the square of the original filter, with no
rescaling of β, κ or J. The threshold includes equality. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

def isingRate (β κ Δ : ℝ) := Real.exp (-(Δ^2)/κ^2 - β*Δ/2)

theorem isingRate_pos (β κ Δ : ℝ) : 0 < isingRate β κ Δ := Real.exp_pos _

theorem isingRate_zero (β κ : ℝ) : isingRate β κ 0 = 1 := by simp [isingRate]

theorem isingRate_square (β κ Δ : ℝ) : fHat β κ Δ ^ 2 = isingRate β κ Δ := by
  rw [sq, fHat, ← Real.exp_add, isingRate]
  congr 1
  ring

theorem isingRate_balance (β κ Δ : ℝ) :
    isingRate β κ Δ = Real.exp (-β*Δ) * isingRate β κ (-Δ) := by
  rw [isingRate, isingRate, ← Real.exp_add, neg_sq]
  congr 1
  ring

theorem isingRate_order_iff (β κ J : ℝ) (hκ : 0 < κ) (hJ : 0 < J) :
    (isingRate β κ (-8*J) ≥ isingRate β κ (-4*J) ∧
      isingRate β κ (-4*J) ≥ isingRate β κ 0 ∧
      isingRate β κ 0 ≥ isingRate β κ (4*J) ∧
      isingRate β κ (4*J) ≥ isingRate β κ (8*J)) ↔ β*κ^2 ≥ 24*J := by
  simp only [ge_iff_le, isingRate, Real.exp_le_exp]
  have hp : 0 < κ^2 := by positivity
  constructor
  · rintro ⟨h, _⟩
    field_simp at h
    linarith
  · intro h
    have hh := mul_le_mul_of_nonneg_left h hJ.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> nlinarith only [h, hJ, hh, sq_nonneg J]

end StationaryStates.Common
