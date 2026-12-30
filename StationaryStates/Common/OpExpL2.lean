import StationaryStates.Batch21

/-! The two matrix norms induce the same topology on the value of each series.
Evaluate the exponential computed with the Hilbert-space operator norm on matrices. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι]
variable (L : Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι)

theorem opExp_l2_apply [DecidableEq ι] (s : ℝ) :
    opExp s L A = @NormedSpace.exp _ _ _
      (@NonUnitalSeminormedRing.toIsTopologicalRing (Obs ι →L[ℂ] Obs ι) _)
      ((s : ℂ) • L.toContinuousLinearMap) A := by
  let T := L.toContinuousLinearMap
  have h := (ContinuousLinearMap.apply ℂ (Obs ι) A).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((s : ℂ) • T))
  refine (opExp_hasSum s L A).unique (h.congr_fun ?_)
  intro n
  change _ = (((n.factorial : ℂ)⁻¹ • ((s : ℂ) • T) ^ n) : Obs ι →L[ℂ] Obs ι) A
  have hp (k : ℕ) : (((s : ℂ) • T) ^ k) A = (s : ℂ) ^ k • (L ^ k) A := by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, pow_zero, one_smul]
      rfl
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, ih,
        map_smul, smul_smul, ← pow_succ', pow_succ' L, Module.End.mul_apply]
      rfl
  rw [ContinuousLinearMap.smul_apply, hp, smul_smul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.coe_smul]

theorem opExp_l2_continuous {p : ℝ → ℝ} {f : ℝ → Obs ι} (hp : Continuous p)
    (hf : Continuous f) : Continuous (fun u => opExp (p u) L (f u)) :=
  opExp_path_continuous L hp hf

end StationaryStates.Common
