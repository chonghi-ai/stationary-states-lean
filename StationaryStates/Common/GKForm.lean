import StationaryStates.Common.CPBasic

/-! Finite sums of drift and jump generators, without commutativity assumptions. -/

noncomputable section
namespace StationaryStates.Common

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Only the jump part is required to be completely positive.
The cancellation at the unit is a condition on the full generator. -/
def GKForm (L : Obs ι →ₗ[ℂ] Obs ι) : Prop :=
  L 1 = 0 ∧ ∃ (J : Obs ι →ₗ[ℂ] Obs ι) (K : Obs ι),
    IsCP J ∧ ∀ A, L A = J A - Kᴴ * A - A * K

theorem gkForm_zero (ι : Type) [Fintype ι] [DecidableEq ι] :
    GKForm (0 : Obs ι →ₗ[ℂ] Obs ι) := by
  refine ⟨rfl, 0, 0, isCP_zero ι, fun X => ?_⟩
  simp

theorem gkForm_add {L M : Obs ι →ₗ[ℂ] Obs ι} (hL : GKForm L) (hM : GKForm M) :
    GKForm (L + M) := by
  obtain ⟨hL1, J, K, hJ, hJK⟩ := hL
  obtain ⟨hM1, P, Q, hP, hPQ⟩ := hM
  refine ⟨by rw [LinearMap.add_apply, hL1, hM1, add_zero], J + P, K + Q,
    hJ.add hP, fun X => ?_⟩
  rw [LinearMap.add_apply, hJK, hPQ, LinearMap.add_apply,
    conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
  abel

theorem gkForm_sum {α : Type} (s : Finset α) (L : α → Obs ι →ₗ[ℂ] Obs ι)
    (hL : ∀ i ∈ s, GKForm (L i)) : GKForm (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact gkForm_zero ι
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact gkForm_add (hL a (Finset.mem_insert_self _ _))
      (ih fun i hi => hL i (Finset.mem_insert_of_mem hi))

end StationaryStates.Common
