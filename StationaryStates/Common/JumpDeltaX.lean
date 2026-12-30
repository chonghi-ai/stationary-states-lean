import StationaryStates.Common.GaussTilt

/-! Difference estimates for the two quadratic expressions in B, Lemma 3.2.
No size condition is imposed on the ambient matrix algebra. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem jumpSquare_delta_le {V W : Obs ι} {m δ : ℝ}
    (hV : ‖V‖ ≤ m) (hW : ‖W‖ ≤ m) (hVW : ‖V - W‖ ≤ δ) :
    ‖Vᴴ * V - Wᴴ * W‖ ≤ 2 * m * δ := by
  have h : Vᴴ * V - Wᴴ * W = (V - W)ᴴ * V + Wᴴ * (V - W) := by
    rw [Matrix.conjTranspose_sub, sub_mul, mul_sub]
    abel
  rw [h]
  calc
    _ ≤ ‖(V - W)ᴴ‖ * ‖V‖ + ‖Wᴴ‖ * ‖V - W‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ δ * m + m * δ := by
      rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose]
      exact add_le_add (mul_le_mul hVW hV (norm_nonneg _) ((norm_nonneg _).trans hVW))
        (mul_le_mul hW hVW (norm_nonneg _) ((norm_nonneg _).trans hW))
    _ = _ := by ring

theorem jumpSandwich_delta_le {V W : Obs ι} {m δ : ℝ}
    (hV : ‖V‖ ≤ m) (hW : ‖W‖ ≤ m) (hVW : ‖V - W‖ ≤ δ) (A : Obs ι) :
    ‖Vᴴ * A * V - Wᴴ * A * W‖ ≤ 2 * m * δ * ‖A‖ := by
  have h : Vᴴ * A * V - Wᴴ * A * W = (V - W)ᴴ * A * V + Wᴴ * A * (V - W) := by
    rw [Matrix.conjTranspose_sub, sub_mul, sub_mul, mul_sub]
    abel
  have hh (X Y : Obs ι) {a c : ℝ} (hX : ‖X‖ ≤ a) (hY : ‖Y‖ ≤ c) :
      ‖Xᴴ * A * Y‖ ≤ a * ‖A‖ * c := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ hY (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans hX) (norm_nonneg _)))
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_right hX (norm_nonneg _)
  rw [h]
  exact (norm_add_le _ _).trans
    ((add_le_add (hh _ _ hVW hV) (hh _ _ hW hVW)).trans_eq (by ring))

section
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
variable (β κ : ℝ) (hκ : 0 < κ) (H' H : Obs ι)
    (hH' : H'.IsHermitian) (hH : H.IsHermitian) (S : α → Obs ι)
    (s₀ : ℝ) (hS : ∑ a, ‖S a‖ ^ 2 ≤ s₀) (B b : ℝ) (hB : 0 ≤ B)
    (hJ : ∀ a s, ‖boxJump β κ s H' (S a) - boxJump β κ s H (S a)‖ ≤
      B * Real.exp (b * |s|) * ‖S a‖)

include hκ hH' hH hS hB hJ in
theorem boxX_delta_le :
    ‖boxX β κ H' S - boxX β κ H S‖ ≤ 2 * kernelMass (fKernel β κ) * s₀ * B := by
  rw [boxX, boxX, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a, 2 * kernelMass (fKernel β κ) * ‖S a‖ ^ 2 * B := by
      refine Finset.sum_le_sum fun a _ => ?_
      have h := jumpSquare_delta_le (boxJump_norm_le β κ hκ H' hH' 0 (S a))
        (boxJump_norm_le β κ hκ H hH 0 (S a)) (hJ a 0)
      refine h.trans_eq ?_
      rw [abs_zero, mul_zero, Real.exp_zero, mul_one]
      ring
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS
        (mul_nonneg (by norm_num) (kernelMass_nonneg _))) hB

end
end StationaryStates.Common
