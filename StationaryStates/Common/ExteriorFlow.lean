import StationaryStates.Batch38

/-! Finite outer sums in the role of the first flow in B L1555–1564.
The exterior contribution is estimated separately along the interior trajectory. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type} [DecidableEq Ω] [Fintype ι] [DecidableEq ι]

theorem exterior_flow_bound (I Z S : Finset Ω) (hi : I ⊆ Z) (hs : Z ⊆ S)
    (G : Ω → Obs ι →ₗ[ℂ] Obs ι) (M : ↥I → Obs ι →ₗ[ℂ] Obs ι)
    (A : Obs ι) (t ε M₀ F D : ℝ) (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (hdiff : ∀ x : ↥I, ‖(G x.val - M x).toContinuousLinearMap‖ ≤ ε)
    (hG : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ y ∈ S, G y) P‖ ≤ ‖P‖)
    (hU : ∀ v ∈ Set.Icc 0 t, ∀ P, ‖opExp v (∑ x, M x) P‖ ≤ ‖P‖)
    (hJ : ∀ y ∈ Z \ I, ∀ u ∈ Set.Icc 0 t,
      ‖G y (opExp u (∑ x, M x) A)‖ ≤ (ε + M₀ * F) * ‖A‖)
    (hfar : ∀ u ∈ Set.Icc 0 t,
      (∑ y ∈ S \ Z, ‖G y (opExp u (∑ x, M x) A)‖) ≤ D * ‖A‖) :
    ‖opExp t (∑ y ∈ S, G y) A - opExp t (∑ x, M x) A‖ ≤
      t * ‖A‖ * ((Z.card : ℝ) * ε + ((Z \ I).card : ℝ) * M₀ * F + D) := by
  refine (duhamel_left_bound _ _ A t ht hG).trans ?_
  calc
    _ ≤ ∫ _u in (0 : ℝ)..t, ‖A‖ * ((Z.card : ℝ) * ε + ((Z \ I).card : ℝ) * M₀ * F + D) := by
      refine intervalIntegral.integral_mono_on ht
        (l2_flow_integrable _ A _ t).norm intervalIntegrable_const ?_
      intro u hu
      have hnear := cut_sum_bound I Z hi G M A _ ε M₀ F hε (hU u hu A)
        hdiff (fun y hy => hJ y hy u hu)
      have hout := (norm_sum_le (S \ Z) (fun y => G y (opExp u (∑ x, M x) A))).trans (hfar u hu)
      rw [← Finset.sum_sdiff hs, add_sub_assoc, LinearMap.add_apply, LinearMap.sum_apply]
      refine (norm_add_le _ _).trans ((add_le_add hout hnear).trans_eq ?_)
      rw [mul_add ‖A‖ _ D, mul_comm D, add_comm]
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc t]

end StationaryStates.Common
