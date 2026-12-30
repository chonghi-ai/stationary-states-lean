import StationaryStates.Batch17

/-! An algebraic check with two copies of a single generator in the same matrix algebra. -/
noncomputable section
namespace StationaryStates.Common

open Matrix

/-- On the matrix unit E₀₁ the two expressions differ by the square of a nonzero scalar. -/
theorem clock_sum_ne_exp_sum (θ : ℝ) (hθ : 0 < θ) :
    let L := timeGen 1 1 one_pos 1 Matrix.isHermitian_one jumpProbe
    let G := clockDiff 1 1 one_pos 1 Matrix.isHermitian_one jumpProbe θ
    G + G ≠ opExp θ (L + L) - LinearMap.id := by
  intro L G he
  let A : Obs (Fin 2) := Matrix.single 0 1 1
  have ha : L A = ((-2 : ℝ) : ℂ) • A := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat] using clock_flat_action.1
  have hd : (L + L) A = ((-2 + -2 : ℝ) : ℂ) • A := by
    rw [LinearMap.add_apply, ha, Complex.ofReal_add, add_smul]
  have hg : G A = (Real.exp (θ * (-2)) : ℂ) • A - A :=
    congrArg (fun B => B - A) (clock_flat_exp θ).1
  have hm := congrArg (fun M : Obs (Fin 2) →ₗ[ℂ] Obs (Fin 2) => M A) he
  dsimp only at hm
  rw [LinearMap.add_apply, hg, LinearMap.sub_apply, LinearMap.id_apply,
    opExp_eigen θ (L + L) _ A hd, mul_add, Real.exp_add] at hm
  have hs := congrArg (fun B : Obs (Fin 2) => (B 0 1).re) hm
  have h01 : A 0 1 = 1 := by simp [A]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, h01, smul_eq_mul, mul_one,
    Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hs
  have ht := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hθ (by norm_num : (-2 : ℝ) < 0))
  nlinarith only [hs, sq_pos_of_ne_zero (sub_ne_zero.mpr ht.ne)]

end StationaryStates.Common
