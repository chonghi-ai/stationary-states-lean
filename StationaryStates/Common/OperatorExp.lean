import StationaryStates.Batch16

/-! The exponential in the Banach algebra of continuous endomorphisms.
Finite dimensionality supplies the continuous operator attached to a complex linear map. -/
noncomputable section
namespace StationaryStates.Common

open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι]

def opExp (θ : ℝ) (L : Obs ι →ₗ[ℂ] Obs ι) : Obs ι →ₗ[ℂ] Obs ι :=
  (NormedSpace.exp ((θ : ℂ) • L.toContinuousLinearMap)).toLinearMap

theorem opExp_zero (L : Obs ι →ₗ[ℂ] Obs ι) : opExp 0 L = LinearMap.id := by
  have hz : (0 : ℂ) • L.toContinuousLinearMap = 0 := by
    ext1 A
    exact (ContinuousLinearMap.smul_apply _ _ _).trans (zero_smul ℂ _)
  rw [opExp, Complex.ofReal_zero, hz, NormedSpace.exp_zero]
  rfl

/-- Evaluate the convergent series on any matrix, with real coefficients. -/
theorem opExp_hasSum (θ : ℝ) (L : Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * θ ^ n) • (L ^ n) A) (opExp θ L A) := by
  let T := L.toContinuousLinearMap
  have h := (ContinuousLinearMap.apply ℂ (Obs ι) A).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((θ : ℂ) • T))
  refine h.congr_fun ?_
  intro n
  change _ = (((n.factorial : ℂ)⁻¹ • ((θ : ℂ) • T) ^ n) : Obs ι →L[ℂ] Obs ι) A
  have hp (k : ℕ) : (((θ : ℂ) • T) ^ k) A = (θ : ℂ) ^ k • (L ^ k) A := by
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

theorem opExp_eigen (θ : ℝ) (L : Obs ι →ₗ[ℂ] Obs ι) (r : ℝ) (A : Obs ι)
    (ha : L A = (r : ℂ) • A) :
    opExp θ L A = (Real.exp (θ * r) : ℂ) • A := by
  have hp (n : ℕ) : (L ^ n) A = ((r ^ n : ℝ) : ℂ) • A := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, ha, smul_smul,
        pow_succ, Complex.ofReal_mul]
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (θ * r)).smul_const A
  rw [Real.exp_eq_exp_ℝ, Complex.coe_smul]
  refine (opExp_hasSum θ L A).unique (h.congr_fun ?_)
  intro n
  dsimp only
  rw [hp, Complex.coe_smul, smul_smul, smul_eq_mul, mul_pow, mul_assoc]

theorem opExp_fixed (θ : ℝ) (L : Obs ι →ₗ[ℂ] Obs ι) (A : Obs ι)
    (ha : L A = 0) : opExp θ L A = A := by
  simpa using opExp_eigen θ L 0 A (by simpa using ha)

end StationaryStates.Common
