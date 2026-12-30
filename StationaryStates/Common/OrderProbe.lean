import StationaryStates.Batch20

/-! A noncommuting two-level check of the pointwise order in the Duhamel integrand. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped Matrix.Norms.Elementwise

theorem opExp_square_zero {ι : Type} [Fintype ι] (s : ℝ)
    (L : Obs ι →ₗ[ℂ] Obs ι) (hL : L ^ 2 = 0) (A : Obs ι) :
    opExp s L A = A + (s : ℂ) • L A := by
  let f := fun n : ℕ => ((n.factorial : ℝ)⁻¹ * s ^ n) • (L ^ n) A
  have hf : ∀ n ∉ ({0, 1} : Finset ℕ), f n = 0 := by
    intro n hn
    obtain _ | _ | k := n
    · simp at hn
    · simp at hn
    · simp only [f, pow_add L k 2, hL, mul_zero, LinearMap.zero_apply, smul_zero]
  have hs : HasSum f (∑ n ∈ ({0, 1} : Finset ℕ), f n) := hasSum_sum_of_ne_finset_zero hf
  rw [(opExp_hasSum s L A).unique hs]
  simp [f, Complex.coe_smul]

def orderL : Obs (Fin 2) →ₗ[ℂ] Obs (Fin 2) :=
  LinearMap.mulLeft ℂ (Matrix.single 0 1 1)

def orderM : Obs (Fin 2) →ₗ[ℂ] Obs (Fin 2) :=
  LinearMap.mulLeft ℂ (Matrix.single 1 0 1)

theorem order_square_zero : orderL ^ 2 = 0 ∧ orderM ^ 2 = 0 := by
  constructor
  · apply LinearMap.ext
    intro A
    rw [pow_two, Module.End.mul_apply, orderL, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
      ← Matrix.mul_assoc, Matrix.single_mul_single_of_ne _ _ _ _ (by decide), Matrix.zero_mul,
      LinearMap.zero_apply]
  · apply LinearMap.ext
    intro A
    rw [pow_two, Module.End.mul_apply, orderM, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
      ← Matrix.mul_assoc, Matrix.single_mul_single_of_ne _ _ _ _ (by decide), Matrix.zero_mul,
      LinearMap.zero_apply]

theorem order_noncommute : orderL (orderM 1) ≠ orderM (orderL 1) := by
  intro he
  have h := congrArg (fun A : Obs (Fin 2) => A 0 0) he
  norm_num [orderL, orderM, Matrix.single_mul_single_same, Matrix.single_apply] at h

/-- At s = 3 and u = 1 the two orders have distinct (0,0) entries. -/
theorem order_integrand_ne :
    opExp 2 orderL ((orderL - orderM) (opExp 1 orderM 1)) ≠
      opExp 1 orderM ((orderL - orderM) (opExp 2 orderL 1)) := by
  intro he
  have h := congrArg (fun A : Obs (Fin 2) => A 0 0) he
  simp only [opExp_square_zero 2 orderL order_square_zero.1,
    opExp_square_zero 1 orderM order_square_zero.2] at h
  simp only [LinearMap.sub_apply, orderL, orderM,
    LinearMap.mulLeft_apply, Matrix.mul_one, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two] at h
  norm_num [Matrix.single_apply] at h

end StationaryStates.Common
