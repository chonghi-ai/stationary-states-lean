import StationaryStates.Common.OrbitSemigroup
import StationaryStates.Common.WeightedComparison

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Nonempty ι] {α : Type} [Fintype α] (β κ : ℝ) (hκ : 0 < κ)
    (H : Obs ι) (hH : H.IsHermitian) (S : α → Obs ι) (s : ℝ)
    (hS : ∀ a, (S a).IsHermitian) (hs : 0 ≤ s)
include hS hs

theorem clockKMS_contraction (A : Obs ι) :
    (kmsForm (boxGibbs β H hH) (clockDiff β κ hκ H hH S s A)
      (clockDiff β κ hκ H hH S s A)).re ≤ (kmsForm (boxGibbs β H hH) A A).re := by
  let U := clockUpdate β κ hκ H hH S
  let γ := boxGibbs β H hH
  let B := U (s/2) A
  have hh : U (s/2) B = U s A := by
    unfold B U clockUpdate
    rw [← orbit_opExp_add,add_halves]
  have he : kmsForm γ A (U s A) = kmsForm γ B B := by
    rw [← hh]
    exact clockUpdate_kms β κ hκ H hH S (s/2) hS A B
  have hpos : 0 ≤ (kmsForm γ B B).re := by
    unfold γ
    rw [boxKMS_basis,energyKMS_sum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_pos (gibbsWeight_pos _ _ _) (gibbsWeight_pos _ _ _)).le (sq_nonneg _)
  have hc : kmsForm γ B (U s B) = kmsForm γ (U s A) (U s A) := by
    have hr : U s B = U (s/2) (U s A) := by
      rw [← hh]
      unfold U clockUpdate
      rw [← orbit_opExp_add,add_halves]
    rw [hr,clockUpdate_kms β κ hκ H hH S (s/2) hS,hh]
  have hb := (Complex.nonpos_iff.mp (clockDiff_kms_nonpos β κ hκ H hH S s hS hs B)).1
  have hu : kmsForm γ (U s A) A = kmsForm γ B B :=
    (clockUpdate_kms β κ hκ H hH S s hS A A).symm.trans he
  have ha : (kmsForm γ B (U s B)).re - (kmsForm γ B B).re ≤ 0 := by
    unfold kmsForm at *
    simpa only [U,γ,clockDiff,LinearMap.sub_apply,LinearMap.id_apply,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re] using hb
  rw [hc] at ha
  change (kmsForm γ (U s A - A) (U s A - A)).re ≤ _
  have hd : kmsForm γ (U s A - A) (U s A - A) =
      kmsForm γ (U s A) (U s A) - kmsForm γ (U s A) A -
      (kmsForm γ A (U s A) - kmsForm γ A A) := by
    simp only [kmsForm,Matrix.conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub]
    abel
  rw [hd,he,hu]
  change _ ≤ (kmsForm γ A A).re
  simp only [Complex.sub_re]
  linarith

theorem clockKMS_iterate (j : ℕ) (A : Obs ι) :
    (kmsForm (boxGibbs β H hH) ((clockDiff β κ hκ H hH S s ^ j) A)
      ((clockDiff β κ hκ H hH S s ^ j) A)).re ≤ (kmsForm (boxGibbs β H hH) A A).re := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (clockKMS_contraction β κ hκ H hH S s hS hs _).trans ih

theorem clockPower_bound (hβ : 0 ≤ β) (j : ℕ) (A : Obs ι) :
    ‖(clockDiff β κ hκ H hH S s ^ j) A‖ ≤
      (Fintype.card ι : ℝ)^3 * Real.exp (β*‖H‖) * ‖A‖ :=
  boxKMS_compare β hβ H hH A _ (clockKMS_iterate β κ hκ H hH S s hS hs j A)

end StationaryStates.Common
