import StationaryStates.Batch36

/-! A L916–925. The interior sum charges only the first local difference. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

omit [Fintype J] in
theorem bulk_local_difference (L G M : J → Obs ι →ₗ[ℂ] Obs ι) (ε : ℝ)
    (hLG : ∀ x, ‖(L x - G x).toContinuousLinearMap‖ ≤ ε)
    (hGM : ∀ x, ‖(G x - M x).toContinuousLinearMap‖ ≤ ε) :
    ∀ x, ‖(L x - M x).toContinuousLinearMap‖ ≤ 2 * ε := by
  intro x
  rw [← sub_add_sub_cancel (L x) (G x) (M x), map_add, two_mul]
  exact (norm_add_le (L x - G x).toContinuousLinearMap (G x - M x).toContinuousLinearMap).trans
    (add_le_add (hLG x) (hGM x))

theorem bulk_interior_sum (L G : J → Obs ι →ₗ[ℂ] Obs ι) (ε t : ℝ) (hε : 0 ≤ ε)
    (hLG : ∀ x, ‖(L x - G x).toContinuousLinearMap‖ ≤ ε)
    (hL : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ x, L x) P‖ ≤ ‖P‖)
    (A : Obs ι) (u : ℝ) (hu : u ∈ Set.Icc 0 t) :
    ∑ x, ‖(L x - G x) (opExp u (∑ z, L z) A)‖ ≤
      (Fintype.card J : ℝ) * ε * ‖A‖ := by
  rw [mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  exact ((L x - G x).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul (hLG x) (hL u hu A) (norm_nonneg _) hε)

end StationaryStates.Common
