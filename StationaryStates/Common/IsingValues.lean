import StationaryStates.Common.IsingField

/-! The four neighbours and the five possible values of Dₓ. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

open scoped Classical

def isingDirections : Finset (Fin 2 → ℤ) :=
  {![1,0], ![-1,0], ![0,1], ![0,-1]}

theorem isingDirections_iff (y : Fin 2 → ℤ) :
    y ∈ isingDirections ↔ isingAdjacent 0 y := by
  simp only [isingDirections, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl|rfl|rfl) <;> norm_num [isingAdjacent]
  · intro h
    simp only [isingAdjacent, Pi.zero_apply, sub_zero] at h
    have hh : (y 0 = 1 ∧ y 1 = 0) ∨ (y 0 = -1 ∧ y 1 = 0) ∨
        (y 0 = 0 ∧ y 1 = 1) ∨ (y 0 = 0 ∧ y 1 = -1) := by
      rw [abs_eq_max_neg, abs_eq_max_neg] at h
      omega
    rcases hh with h|h|h|h
    · left; funext i; fin_cases i <;> simp [h]
    · right; left; funext i; fin_cases i <;> simp [h]
    · right; right; left; funext i; fin_cases i <;> simp [h]
    · right; right; right; funext i; fin_cases i <;> simp [h]

theorem isingNeighbors_eq (x : Fin 2 → ℤ) :
    isingNeighbors x = isingDirections.image (fun y => y+x) := by
  ext y
  rw [isingNeighbors_mem, Finset.mem_image]
  constructor
  · intro h
    exact ⟨y-x, (isingDirections_iff _).mpr (by simpa using h.shift x), sub_add_cancel _ _⟩
  · rintro ⟨z,hz,rfl⟩
    simpa using ((isingDirections_iff _).mp hz).shift (-x)

theorem isingNeighbors_card (x : Fin 2 → ℤ) : (isingNeighbors x).card = 4 := by
  rw [isingNeighbors_eq, Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
  decide

theorem isingDelta_values (J : ℝ) (x : Fin 2 → ℤ) (η : (Fin 2 → ℤ) → Fin 2) :
    isingDelta J x η ∈ ({-8*J, -4*J, 0, 4*J, 8*J} : Finset ℝ) := by
  let P := (isingNeighbors x).filter (fun y => η y = 0)
  have hs : (∑ y ∈ isingNeighbors x, isingSign (η y)) = 2*(P.card:ℝ)-4 := by
    have he (y) : isingSign (η y) = 2*(if η y = 0 then (1:ℝ) else 0) - 1 := by
      unfold isingSign
      split <;> norm_num
    simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one, isingNeighbors_card, P]
    norm_num
  have hp : P.card ≤ 4 := (Finset.card_filter_le _ _).trans_eq (isingNeighbors_card x)
  rw [isingDelta, hs, isingSign]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  interval_cases hm : P.card <;> split <;> norm_num <;> ring_nf <;> simp

end StationaryStates.Common
