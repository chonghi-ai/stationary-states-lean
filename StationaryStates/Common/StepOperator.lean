import StationaryStates.Common.UcpExponential

/-! A Lemma 3.3. The signed update is the negative of the manuscript M.
Only norms of powers enter the quantitative estimate. -/

noncomputable section
namespace StationaryStates.Common

open Filter
open scoped Topology

variable {E : Type} [CStarAlgebra E] (L : E →L[ℂ] E)

def stepOperator (s : ℝ) : E →L[ℂ] E :=
  ((2 : ℂ)⁻¹) • (ambientExp L s - ContinuousLinearMap.id ℂ E)

theorem stepOperator_apply (s : ℝ) (A : E) :
    stepOperator L s A = (2 : ℂ)⁻¹ • (ambientExp L s A - A) := rfl

theorem stepOperator_contract (s : ℝ) (h : ‖ambientExp L s‖ ≤ 1) :
    ‖stepOperator L s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  rw [stepOperator_apply, norm_smul, norm_inv, Complex.norm_ofNat, one_mul]
  have hb := (norm_sub_le (ambientExp L s A) A).trans
    (add_le_add (ContinuousLinearMap.le_of_opNorm_le _ h A) (le_refl _))
  linarith only [hb]

theorem stepOperator_diff (L' : E →L[ℂ] E) (s : ℝ) :
    ‖stepOperator L s - stepOperator L' s‖ =
      (2 : ℝ)⁻¹ * ‖ambientExp L s - ambientExp L' s‖ := by
  have ha : stepOperator L s - stepOperator L' s =
      (2 : ℂ)⁻¹ • (ambientExp L s - ambientExp L' s) := by
    ext1 A
    rw [ContinuousLinearMap.sub_apply, stepOperator_apply, stepOperator_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ← smul_sub, sub_sub_sub_cancel_right]
  rw [ha, norm_smul, norm_inv, Complex.norm_ofNat]

theorem stepOperator_pow_bound (s : ℝ) (h : ‖stepOperator L s‖ ≤ 1)
    (j : ℕ) (A : E) : ‖(stepOperator L s ^ j) A‖ ≤ ‖A‖ := by
  induction j with
  | zero => rw [pow_zero]; exact le_rfl
  | succ j ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    exact (ContinuousLinearMap.le_of_opNorm_le _ h _).trans ((one_mul _).le.trans ih)

theorem stepOperator_power_delta (L' : E →L[ℂ] E) (s : ℝ) (hM : ‖stepOperator L s‖ ≤ 1)
    (hN : ‖stepOperator L' s‖ ≤ 1) (j : ℕ) (A : E) :
    ‖(stepOperator L s ^ j) A - (stepOperator L' s ^ j) A‖ ≤
      (j : ℝ)*‖stepOperator L s - stepOperator L' s‖*‖A‖ := by
  induction j with
  | zero => rw [pow_zero, pow_zero, sub_self, norm_zero, Nat.cast_zero, zero_mul, zero_mul]
  | succ j ih =>
    let U := stepOperator L s
    let V := stepOperator L' s
    let X := (U ^ j) A
    let Y := (V ^ j) A
    rw [pow_succ', pow_succ' (stepOperator L' s), ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply, Nat.cast_succ]
    calc
      ‖U X - V Y‖ = ‖U (X - Y) + (U - V) Y‖ := by
        rw [map_sub, ContinuousLinearMap.sub_apply, sub_add_sub_cancel]
      _ ≤ ‖U (X - Y)‖ + ‖(U - V) Y‖ := norm_add_le _ _
      _ ≤ (1 : ℝ) * ‖X - Y‖ + ‖U - V‖ * ‖Y‖ := add_le_add
        (ContinuousLinearMap.le_of_opNorm_le _ hM _) ((U - V).le_opNorm _)
      _ ≤ (j : ℝ) * ‖U - V‖ * ‖A‖ + ‖U - V‖ * ‖A‖ := by
        rw [one_mul]
        exact add_le_add ih (mul_le_mul_of_nonneg_left
          (stepOperator_pow_bound L' s hN j A) (norm_nonneg _))
      _ = _ := by rw [add_mul,one_mul,add_mul]

theorem stepOperator_power_compare (L' : E →L[ℂ] E) (s : ℝ) (hM : ‖stepOperator L s‖ ≤ 1)
    (hN : ‖stepOperator L' s‖ ≤ 1) (j : ℕ) (A : E) :
    ‖(stepOperator L s ^ j) A‖ ≤ ‖(stepOperator L' s ^ j) A‖ +
      (j : ℝ)*‖stepOperator L s - stepOperator L' s‖*‖A‖ := by
  have h := (norm_sub_norm_le _ _).trans (stepOperator_power_delta L L' s hM hN j A)
  linarith only [h]

end StationaryStates.Common
