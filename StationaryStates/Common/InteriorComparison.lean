import StationaryStates.Batch25

/-! A L925 and L928–930. The local error is an explicit hypothesis. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- Two local errors per interior site, uniformly up to the prescribed time. -/
theorem interior_flow_bound (L M : J → Obs ι →ₗ[ℂ] Obs ι) (t ε : ℝ) (hε : 0 ≤ ε)
    (hdiff : ∀ x, ‖(L x - M x).toContinuousLinearMap‖ ≤ 2 * ε)
    (hL : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ x, L x) P‖ ≤ ‖P‖)
    (hM : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ x, M x) P‖ ≤ ‖P‖) :
    ∀ u ∈ Set.Icc 0 t, ‖(opExp u (∑ x, L x) - opExp u (∑ x, M x)).toContinuousLinearMap‖ ≤
      2 * t * (Fintype.card J : ℝ) * ε := by
  intro u hu
  have hsub : Set.Icc 0 u ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hu.2
  refine (duhamel_map_bound (∑ x, L x) (∑ x, M x) u hu.1
    (fun v hv => hL v (hsub hv)) (fun v hv => hM v (hsub hv))).trans ?_
  have hsum : ‖((∑ x, L x) - ∑ x, M x).toContinuousLinearMap‖ ≤
      (Fintype.card J : ℝ) * (2 * ε) := by
    rw [← Finset.sum_sub_distrib, map_sum]
    refine (norm_sum_le Finset.univ (fun x => (L x - M x).toContinuousLinearMap)).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hdiff x)
  exact (mul_le_mul_of_nonneg_left hsum hu.1).trans
    ((mul_le_mul_of_nonneg_right hu.2 (by positivity)).trans_eq (by ring))

/-- Transfer a boundary estimate from the interior ball flow R to the flow S. -/
theorem interior_transfer (G S R : Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι)
    (t ε M₀ F : ℝ) (c : ℕ) (hG : ‖G.toContinuousLinearMap‖ ≤ M₀)
    (hSR : ‖(S - R).toContinuousLinearMap‖ ≤ 2 * t * (c : ℝ) * ε)
    (hR : ‖G (R A)‖ ≤ (ε + M₀ * F) * ‖A‖) :
    ‖G (S A)‖ ≤ ((2 * M₀ * t * c + 1) * ε + M₀ * F) * ‖A‖ := by
  have hA : ‖(S - R) A‖ ≤ 2 * t * (c : ℝ) * ε * ‖A‖ :=
    ((S - R).toContinuousLinearMap.le_opNorm A).trans
      (mul_le_mul_of_nonneg_right hSR (norm_nonneg A))
  calc
    _ = ‖G ((S - R) A) + G (R A)‖ := by rw [← map_add, LinearMap.sub_apply, sub_add_cancel]
    _ ≤ ‖G ((S - R) A)‖ + ‖G (R A)‖ := norm_add_le _ _
    _ ≤ M₀ * (2 * t * (c : ℝ) * ε * ‖A‖) + (ε + M₀ * F) * ‖A‖ := by
      exact add_le_add ((G.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul hG hA (norm_nonneg _) ((norm_nonneg G.toContinuousLinearMap).trans hG))) hR
    _ = _ := by ring

end StationaryStates.Common
