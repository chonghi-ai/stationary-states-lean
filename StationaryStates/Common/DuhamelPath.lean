import StationaryStates.Batch20

/-! Differentiate a product in the noncommutative algebra of endomorphisms.
Keep the generator of the first exponential on the right and of the second on the left. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι]
variable (L M : Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι)

theorem opExp_real_apply (s : ℝ) :
    opExp s L A = NormedSpace.exp (s • L.toContinuousLinearMap) A := by
  have he : (s : ℂ) • L.toContinuousLinearMap = s • L.toContinuousLinearMap := by
    ext1 B
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, Complex.coe_smul]
  rw [opExp, he]
  rfl

theorem opExp_path_continuous {p : ℝ → ℝ} {f : ℝ → Obs ι} (hp : Continuous p)
    (hf : Continuous f) : Continuous (fun u => opExp (p u) L (f u)) := by
  have he : Continuous (fun r : ℝ => NormedSpace.exp (r • L.toContinuousLinearMap)) :=
    continuous_iff_continuousAt.mpr fun r =>
      (hasDerivAt_exp_smul_const L.toContinuousLinearMap r).continuousAt
  simp only [opExp_real_apply]
  exact (he.comp hp).clm_apply hf

theorem duhamel_path_deriv (s u : ℝ) :
    HasDerivAt (fun v => opExp (s - v) L (opExp v M A))
      (-(opExp (s - u) L ((L - M) (opExp u M A)))) u := by
  let E := fun r : ℝ => NormedSpace.exp (r • L.toContinuousLinearMap)
  let F := fun r : ℝ => NormedSpace.exp (r • M.toContinuousLinearMap)
  have hl : HasDerivAt (fun v => E (s - v)) (-(E (s - u) * L.toContinuousLinearMap)) u := by
    have hx := (hasDerivAt_exp_smul_const L.toContinuousLinearMap (s - u)).scomp u
      ((hasDerivAt_id' u).const_sub s)
    rw [neg_one_smul] at hx
    exact hx
  have hr : HasDerivAt F (M.toContinuousLinearMap * F u) u :=
    hasDerivAt_exp_smul_const' M.toContinuousLinearMap u
  let ev := (ContinuousLinearMap.apply ℂ (Obs ι) A).restrictScalars ℝ
  have ha := ev.hasFDerivAt.comp_hasDerivAt u (hl.mul hr)
  simp only [opExp_real_apply]
  have hval : -(E (s - u) ((L - M) (F u A))) =
      ev ((-(E (s - u) * L.toContinuousLinearMap)) * F u +
        E (s - u) * (M.toContinuousLinearMap * F u)) := by
    change _ = ((-(E (s - u) * L.toContinuousLinearMap)) * F u +
        E (s - u) * (M.toContinuousLinearMap * F u)) A
    simp only [LinearMap.sub_apply, map_sub, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply]
    change -(E (s - u) (L (F u A)) - E (s - u) (M (F u A))) =
      -(E (s - u) (L (F u A))) + E (s - u) (M (F u A))
    rw [neg_sub, sub_eq_add_neg, add_comm]
  change HasDerivAt (fun v => E (s - v) (F v A)) (-(E (s - u) ((L - M) (F u A)))) u
  rw [hval]
  exact ha

end StationaryStates.Common
