import StationaryStates.Common.L2Interval

/-! Conditional comparison of two finite-volume flows in the C* norm. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L M : Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι)

theorem opExp_opNorm_le_one_iff (t : ℝ) :
    ‖(opExp t L).toContinuousLinearMap‖ ≤ 1 ↔ ∀ R, ‖opExp t L R‖ ≤ ‖R‖ := by
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  simp only [one_mul]
  rfl

theorem left_integral_bound (N : Obs ι →ₗ[ℂ] Obs ι) (s : ℝ) (hs : 0 ≤ s)
    (hL : ∀ t ∈ Set.Icc 0 s, ∀ R, ‖opExp t L R‖ ≤ ‖R‖) :
    ‖∫ u in (0 : ℝ)..s, opExp (s - u) L (N (opExp u M A))‖ ≤
      ∫ u in (0 : ℝ)..s, ‖N (opExp u M A)‖ := by
  refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
  refine intervalIntegral.integral_mono_on hs (l2_duhamel_integrable L M A N s).norm
    (l2_flow_integrable M A N s).norm ?_
  intro u hu
  exact hL (s-u) ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩ _

/-- B L1567. The right trajectory remains inside the integrand. -/
theorem duhamel_left_bound (s : ℝ) (hs : 0 ≤ s)
    (hL : ∀ t ∈ Set.Icc 0 s, ∀ R, ‖opExp t L R‖ ≤ ‖R‖) :
    ‖opExp s L A - opExp s M A‖ ≤ ∫ u in (0 : ℝ)..s, ‖(L - M) (opExp u M A)‖ := by
  rw [opExp_duhamel_l2]
  exact left_integral_bound L M A (L - M) s hs hL

theorem duhamel_both_bound (s : ℝ) (hs : 0 ≤ s)
    (hL : ∀ t ∈ Set.Icc 0 s, ∀ R, ‖opExp t L R‖ ≤ ‖R‖)
    (hM : ∀ t ∈ Set.Icc 0 s, ∀ R, ‖opExp t M R‖ ≤ ‖R‖) :
    ‖opExp s L A - opExp s M A‖ ≤ s * ‖(L - M).toContinuousLinearMap‖ * ‖A‖ := by
  refine (duhamel_left_bound L M A s hs hL).trans ?_
  calc
    _ ≤ ∫ _u in (0 : ℝ)..s, ‖(L - M).toContinuousLinearMap‖ * ‖A‖ := by
      refine intervalIntegral.integral_mono_on hs (l2_flow_integrable M A (L - M) s).norm
        intervalIntegrable_const ?_
      intro u hu
      exact ((L-M).toContinuousLinearMap.le_opNorm (opExp u M A)).trans
        (mul_le_mul_of_nonneg_left (hM u hu A) (norm_nonneg _))
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc]

/-- A L925 and B L701. Both map norms are induced by the matrix C* norm. -/
theorem duhamel_map_bound (s : ℝ) (hs : 0 ≤ s)
    (hL : ∀ t ∈ Set.Icc 0 s, ∀ R, ‖opExp t L R‖ ≤ ‖R‖)
    (hM : ∀ t ∈ Set.Icc 0 s, ∀ R, ‖opExp t M R‖ ≤ ‖R‖) :
    ‖(opExp s L - opExp s M).toContinuousLinearMap‖ ≤ s * ‖(L-M).toContinuousLinearMap‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hs (norm_nonneg (L-M).toContinuousLinearMap))
    (fun R => duhamel_both_bound L M R s hs hL hM)

end StationaryStates.Common
