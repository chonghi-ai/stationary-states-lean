import StationaryStates.Batch37

/-! A L944–949. Differentiate the scalar observable of the actual finite-box flow.
Only its continuous derivative is integrated. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem scalar_flow_deriv (V : Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι)
    (ν : Obs ι →L[ℂ] ℂ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => ν (opExp t V A)) (ν (V (opExp u V A))) u := by
  letI : IsTopologicalRing (Obs ι →L[ℂ] Obs ι) :=
    @NonUnitalSeminormedRing.toIsTopologicalRing (Obs ι →L[ℂ] Obs ι) _
  let T := V.toContinuousLinearMap
  have he (t : ℝ) : opExp t V A = NormedSpace.exp (t • T) A := by
    have hs : (t : ℂ) • T = t • T := by
      ext1 P
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, Complex.coe_smul]
    rw [opExp_l2_apply, ← hs]
  let ev := (ν.comp (ContinuousLinearMap.apply ℂ (Obs ι) A)).restrictScalars ℝ
  simp only [he]
  exact ev.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const' T u)

theorem scalar_flow_integral_bound (V : Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι)
    (ν : Obs ι →L[ℂ] ℂ) (s C : ℝ) (hs : 0 ≤ s)
    (h : ∀ u ∈ Set.Icc 0 s, ‖ν (V (opExp u V A))‖ ≤ C) :
    ‖ν (opExp s V A) - ν A‖ ≤ s * C := by
  have hflow : Continuous (fun u : ℝ => opExp u V A) :=
    opExp_l2_continuous V continuous_id continuous_const
  have hc : Continuous (fun u : ℝ => ν (V (opExp u V A))) :=
    ν.continuous.comp (V.continuous_of_finiteDimensional.comp hflow)
  have hi := hc.intervalIntegrable 0 s (μ := volume)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => scalar_flow_deriv V A ν u) hi
  simp only [opExp_zero, LinearMap.id_apply] at hFTC
  rw [← hFTC]
  refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
  calc
    _ ≤ ∫ _u in (0 : ℝ)..s, C :=
      intervalIntegral.integral_mono_on hs hi.norm intervalIntegrable_const h
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

end StationaryStates.Common
