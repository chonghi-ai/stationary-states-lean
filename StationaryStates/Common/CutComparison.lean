import StationaryStates.Batch25

/-! The finite-box comparison in B L1566–1575, under local error bounds. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {Ω : Type} [DecidableEq Ω] {ι : Type}
variable (I W : Finset Ω) (hi : I ⊆ W)
variable (L : Ω → Obs ι →ₗ[ℂ] Obs ι) (M : ↥I → Obs ι →ₗ[ℂ] Obs ι)

include hi

/-- The outer sum splits disjointly before the inner generator is subtracted. -/
theorem cut_difference :
    (∑ x ∈ W, L x) - (∑ x, M x) =
      (∑ y ∈ W \ I, L y) + (∑ x : ↥I, (L x.val - M x)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_coe_sort I L, ← add_sub_assoc, Finset.sum_sdiff hi]

variable [Fintype ι] [DecidableEq ι]

theorem cut_sum_bound (A B : Obs ι) (ε M₀ F : ℝ) (hε : 0 ≤ ε) (hB : ‖B‖ ≤ ‖A‖)
    (hdiff : ∀ x : ↥I, ‖(L x.val - M x).toContinuousLinearMap‖ ≤ ε)
    (hJ : ∀ y ∈ W \ I, ‖L y B‖ ≤ (ε + M₀ * F) * ‖A‖) :
    ‖((∑ x ∈ W, L x) - (∑ x, M x)) B‖ ≤
      ‖A‖ * ((W.card : ℝ) * ε + ((W \ I).card : ℝ) * M₀ * F) := by
  have hI (x : ↥I) : ‖(L x.val - M x) B‖ ≤ ε * ‖A‖ :=
    ((L x.val - M x).toContinuousLinearMap.le_opNorm B).trans
      (mul_le_mul (hdiff x) hB (norm_nonneg _) hε)
  rw [cut_difference I W hi L M, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hJ))
    ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ (fun x _ => hI x)))).trans ?_
  rw [nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
    ← Finset.card_sdiff_add_card_eq_card hi, Nat.cast_add]
  exact le_of_eq (by ring)

/-- Duhamel comparison with a uniform bound on the boundary along the interior flow. -/
theorem cut_flow_bound (A : Obs ι) (t ε M₀ F : ℝ) (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hdiff : ∀ x : ↥I, ‖(L x.val - M x).toContinuousLinearMap‖ ≤ ε)
    (hL : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ x ∈ W, L x) P‖ ≤ ‖P‖)
    (hM : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ x, M x) P‖ ≤ ‖P‖)
    (hJ : ∀ y ∈ W \ I, ∀ u ∈ Set.Icc 0 t,
      ‖L y (opExp u (∑ x, M x) A)‖ ≤ (ε + M₀ * F) * ‖A‖) :
    ‖opExp t (∑ x ∈ W, L x) A - opExp t (∑ x, M x) A‖ ≤
      t * ‖A‖ * ((W.card : ℝ) * ε + ((W \ I).card : ℝ) * M₀ * F) := by
  refine (duhamel_left_bound _ _ A t ht hL).trans ?_
  calc
    _ ≤ ∫ _u in (0 : ℝ)..t, ‖A‖ * ((W.card : ℝ) * ε + ((W \ I).card : ℝ) * M₀ * F) := by
      refine intervalIntegral.integral_mono_on ht
        (l2_flow_integrable _ A _ t).norm intervalIntegrable_const ?_
      intro u hu
      exact cut_sum_bound I W hi L M A _ ε M₀ F hε (hM u hu A) hdiff (fun y hy => hJ y hy u hu)
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc t]

end StationaryStates.Common
