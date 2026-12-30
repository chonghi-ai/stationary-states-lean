import StationaryStates.Common.OpExpL2

/-! Transfer the Batch 21 interval integrals along the identity in the common
matrix topology. No estimate of a change-of-norm constant is used. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
variable {ι : Type} [Fintype ι]

open scoped Matrix.Norms.Elementwise in
theorem entry_interval_transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E] (e : Obs ι →L[ℂ] E)
    {a b : ℝ} {f : ℝ → Obs ι} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun u => e (f u)) volume a b ∧
      (∫ u in a..b, e (f u)) = e (∫ u in a..b, f u) :=
  ⟨⟨e.integrable_comp hf.1, e.integrable_comp hf.2⟩, e.intervalIntegral_comp_comm hf⟩

open scoped Matrix.Norms.L2Operator
variable [DecidableEq ι]
variable (L M : Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι)

theorem cstar_obs_norm : ‖A‖ = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ :=
  Matrix.cstar_norm_def A

theorem l2_duhamel_integrable (N : Obs ι →ₗ[ℂ] Obs ι) (s : ℝ) :
    IntervalIntegrable (fun u => opExp (s - u) L (N (opExp u M A))) volume 0 s :=
  (entry_interval_transfer (E := Obs ι) (ContinuousLinearMap.id ℂ (Obs ι))
    (duhamel_integrable L M A N s)).1

theorem opExp_duhamel_l2 (s : ℝ) :
    opExp s L A - opExp s M A =
      ∫ u in (0 : ℝ)..s, opExp (s - u) L ((L - M) (opExp u M A)) :=
  (opExp_duhamel L M A s).trans
    (entry_interval_transfer (E := Obs ι) (ContinuousLinearMap.id ℂ (Obs ι))
      (duhamel_integrable L M A (L - M) s)).2.symm

theorem l2_flow_integrable (N : Obs ι →ₗ[ℂ] Obs ι) (s : ℝ) :
    IntervalIntegrable (fun u => N (opExp u M A)) volume 0 s := by
  have hc : Continuous (fun u : ℝ => opExp u M A) :=
    opExp_l2_continuous M continuous_id continuous_const
  exact (N.continuous_of_finiteDimensional.comp hc).intervalIntegrable _ _

end StationaryStates.Common
