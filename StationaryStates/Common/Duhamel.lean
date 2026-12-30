import StationaryStates.Common.DuhamelPath

/-! Oriented interval integrals for the difference of two actual flows. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι]
variable (L M : Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι)

theorem duhamel_integrable (N : Obs ι →ₗ[ℂ] Obs ι) (s : ℝ) :
    IntervalIntegrable (fun u => opExp (s - u) L (N (opExp u M A))) volume 0 s := by
  have hc : Continuous (fun u : ℝ => opExp u M A) :=
    opExp_path_continuous M continuous_id continuous_const
  exact (opExp_path_continuous L (continuous_const.sub continuous_id)
    (N.continuous_of_finiteDimensional.comp hc)).intervalIntegrable _ _

/-- Keep the left flow at time s - u. In this direction the difference is M - L. -/
theorem duhamel_right_sub_left (s : ℝ) :
    opExp s M A - opExp s L A =
      ∫ u in (0 : ℝ)..s, opExp (s - u) L ((M - L) (opExp u M A)) := by
  have hder (u : ℝ) : HasDerivAt (fun v => opExp (s - v) L (opExp v M A))
      (opExp (s - u) L ((M - L) (opExp u M A))) u := by
    rw [← neg_sub L M, LinearMap.neg_apply, map_neg]
    exact duhamel_path_deriv L M A s u
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u)
    (duhamel_integrable L M A (M - L) s)
  simpa only [sub_self, sub_zero, opExp_zero, LinearMap.id_apply] using he.symm

/-- B L701, L1567. No interchange of L and M in the derivative. -/
theorem opExp_duhamel (s : ℝ) :
    opExp s L A - opExp s M A =
      ∫ u in (0 : ℝ)..s, opExp (s - u) L ((L - M) (opExp u M A)) := by
  rw [← neg_sub (opExp s M A) (opExp s L A), duhamel_right_sub_left]
  simp only [← neg_sub L M, LinearMap.neg_apply, map_neg, intervalIntegral.integral_neg, neg_neg]

end StationaryStates.Common
