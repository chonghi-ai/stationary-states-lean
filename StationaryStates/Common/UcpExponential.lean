import StationaryStates.Batch52

/-! An exponential of bounded operators on a complex Banach space. Its action
on an invariant finite matrix algebra agrees with the earlier matrix exponential. -/
noncomputable section
namespace StationaryStates.Common

open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {E : Type} [CStarAlgebra E]
    (L : E →L[ℂ] E)

def ambientExp (t : ℝ) : E →L[ℂ] E := NormedSpace.exp (t • L)

theorem ambientExp_zero : ambientExp L 0 = ContinuousLinearMap.id ℂ E := by
  have hz : (0 : ℝ) • L = 0 := by
    ext1 A
    exact (ContinuousLinearMap.smul_apply _ _ _).trans (zero_smul ℝ _)
  rw [ambientExp, hz, NormedSpace.exp_zero]
  rfl

theorem ambientExp_add (s t : ℝ) : ambientExp L (s + t) = ambientExp L s * ambientExp L t := by
  have hadd : (s + t) • L = s • L + t • L := by
    ext1 A
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, add_smul]
  have hcom : Commute (s • L) (t • L) := by
    show (s • L) * (t • L) = (t • L) * (s • L)
    ext1 A
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
      L.map_smul_of_tower, smul_smul, mul_comm s t]
  rw [ambientExp, hadd, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcom
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℂ] E)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℂ] E)).symm ▸ edist_lt_top _ _)]
  rfl

theorem ambientExp_hasSum (A : E) (t : ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * t ^ n) • (L ^ n) A) (ambientExp L t A) := by
  have h := (ContinuousLinearMap.apply ℂ E A).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • L))
  refine h.congr_fun ?_
  intro n
  have hp (k : ℕ) : ((t • L) ^ k) A = t ^ k • (L ^ k) A := by
    induction k with
    | zero => rw [pow_zero, pow_zero, pow_zero, one_smul]
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, ih,
        L.map_smul_of_tower, smul_smul, ← pow_succ', pow_succ' L, ContinuousLinearMap.mul_apply]
  rw [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, hp, smul_smul]

theorem ambientExp_intertwine {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : Obs ι →⋆ₐ[ℂ] E) (M : Obs ι →ₗ[ℂ] Obs ι)
    (h : ∀ A, L (j A) = j (M A)) (A : Obs ι) (t : ℝ) :
    ambientExp L t (j A) = j (opExp t M A) := by
  have hp (n : ℕ) : (L ^ n) (j A) = j ((M ^ n) A) := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ' M, ContinuousLinearMap.mul_apply, Module.End.mul_apply, ih, h]
  have hs := (j.toAlgHom.toLinearMap.restrictScalars ℝ).toContinuousLinearMap.hasSum
    (opExp_hasSum t M A)
  refine (ambientExp_hasSum L (j A) t).unique (hs.congr_fun ?_)
  intro n
  rw [map_smul, hp]
  rfl

theorem ambientExp_deriv (A : E) (t : ℝ) :
    HasDerivAt (fun u => ambientExp L u A) (ambientExp L t (L A)) t := by
  let e := (ContinuousLinearMap.apply ℂ E A).restrictScalars ℝ
  exact e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const L t)

theorem ambientExp_continuous (A : E) : Continuous (fun t => ambientExp L t A) :=
  continuous_iff_continuousAt.mpr fun t => (ambientExp_deriv L A t).continuousAt

theorem ambientExp_integral (A : E) (t : ℝ) :
    ambientExp L t A - A = ∫ u in (0 : ℝ)..t, ambientExp L u (L A) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
    (fun u _ => ambientExp_deriv L A u) ((ambientExp_continuous L (L A)).intervalIntegrable _ _)
  rw [ambientExp_zero, ContinuousLinearMap.id_apply] at h
  exact h.symm

end StationaryStates.Common
