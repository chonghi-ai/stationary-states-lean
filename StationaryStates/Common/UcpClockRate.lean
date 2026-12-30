import StationaryStates.Batch52

/-! B v4 L1841–1861. The scalar chord estimate including M = 0,
and the bound on real eigenvalues in the original operator norm. -/
noncomputable section
namespace StationaryStates.Common

def clockRate (M θ : ℝ) : ℝ := (1 - Real.exp (-θ * M)) / M

theorem clockRate_nonneg {M θ : ℝ} (hM : 0 ≤ M) (hθ : 0 ≤ θ) :
    0 ≤ clockRate M θ :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) hM))) hM

theorem clockRate_pos {M θ : ℝ} (hM : 0 < M) (hθ : 0 < θ) : 0 < clockRate M θ :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
    (neg_neg_of_pos hθ) hM))) hM

theorem clockRate_chord (θ : ℝ) {r M : ℝ} (hr : r ≤ 0) (hb : |r| ≤ M) :
    Real.exp (θ * r) - 1 - clockRate M θ * r ≤ 0 := by
  have hrM := (abs_le.mp hb).1
  have hM : 0 ≤ M := (abs_nonneg _).trans hb
  rcases hM.eq_or_lt with h | h
  · have he : r = 0 := by linarith
    simp [he]
  have hn : 0 ≤ -r / M := div_nonneg (neg_nonneg.mpr hr) h.le
  have hp : 0 ≤ 1 - -r / M := sub_nonneg.mpr ((div_le_one h).mpr (by linarith))
  have hv := convexOn_exp.2 (Set.mem_univ (-θ*M)) (Set.mem_univ (0:ℝ)) hn hp (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, Real.exp_zero,
    show -r / M * (-θ*M) = θ * r by field_simp] at hv
  unfold clockRate
  simp only [div_eq_mul_inv] at hv ⊢
  linarith

theorem real_eigenvalue_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →ₗ[ℂ] E) {M : ℝ} (hM : ∀ v, ‖L v‖ ≤ M * ‖v‖)
    (r : ℝ) (v : E) (hv : v ≠ 0) (he : L v = (r : ℂ) • v) :
    |r| ≤ M := by
  have h := hM v
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hv)

end StationaryStates.Common
