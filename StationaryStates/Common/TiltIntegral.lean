import StationaryStates.Common.TiltFlow

/-! Exponential moment estimates for filtered dynamics in a common outer algebra. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem shiftedAverage_tilt_le (φ : ℝ → ℂ) (hφ : Integrable φ volume)
    (H' H : Obs ι) (hH' : H'.IsHermitian) (hH : H.IsHermitian)
    (A : Obs ι) (B b : ℝ) (hB : 0 ≤ B) (hb : 0 ≤ b) (hf : HasTilt φ b)
    (ht : ∀ t, ‖boxEvolution H' t A - boxEvolution H t A‖ ≤ B * Real.exp (b * |t|) * ‖A‖)
    (s : ℝ) :
    ‖boxEvolution H' s (boxAverage H' φ A) - boxEvolution H s (boxAverage H φ A)‖ ≤
      (B * tiltedMass φ b) * Real.exp (b * |s|) * ‖A‖ := by
  obtain ⟨hi', he'⟩ := boxAverage_shift H' hH' φ hφ A s
  obtain ⟨hi, he⟩ := boxAverage_shift H hH φ hφ A s
  rw [he', he, ← integral_sub hi' hi]
  let C := B * Real.exp (b * |s|) * ‖A‖
  unfold HasTilt at hf
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t, ‖φ t‖ * Real.exp (b * |t|) * C := by
      refine integral_mono (hi'.sub hi).norm (hf.mul_const C) ?_
      intro t
      dsimp only
      rw [← smul_sub, norm_smul]
      have hp : Real.exp (b * |t+s|) ≤ Real.exp (b * |t|) * Real.exp (b * |s|) := by
        rw [← Real.exp_add, ← mul_add]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le t s) hb)
      have hpt := (ht (t+s)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp hB) (norm_nonneg _))
      refine (mul_le_mul_of_nonneg_left hpt (norm_nonneg _)).trans_eq ?_
      dsimp only [C]
      ring
    _ = _ := by
      rw [integral_mul_const]
      change tiltedMass φ b * C = _
      dsimp only [C]
      ring

theorem boxJump_tilt_le (β κ : ℝ) (hκ : 0 < κ)
    (H' H : Obs ι) (hH' : H'.IsHermitian) (hH : H.IsHermitian)
    (A : Obs ι) (B b : ℝ) (hB : 0 ≤ B) (hb : 0 ≤ b) (hf : HasTilt (fKernel β κ) b)
    (ht : ∀ t, ‖boxEvolution H' t A - boxEvolution H t A‖ ≤ B * Real.exp (b * |t|) * ‖A‖)
    (s : ℝ) :
    ‖boxJump β κ s H' A - boxJump β κ s H A‖ ≤
      (B * tiltedMass (fKernel β κ) b) * Real.exp (b * |s|) * ‖A‖ :=
  shiftedAverage_tilt_le _ (fKernel_integrable β κ hκ) H' H hH' hH A B b hB hb hf ht s

theorem boxAverage_tilt_le (φ : ℝ → ℂ) (hφ : Integrable φ volume)
    (H' H : Obs ι) (hH' : H'.IsHermitian) (hH : H.IsHermitian)
    (A : Obs ι) (B b : ℝ) (hB : 0 ≤ B) (hb : 0 ≤ b) (hf : HasTilt φ b)
    (ht : ∀ t, ‖boxEvolution H' t A - boxEvolution H t A‖ ≤ B * Real.exp (b * |t|) * ‖A‖) :
    ‖boxAverage H' φ A - boxAverage H φ A‖ ≤ (B * tiltedMass φ b) * ‖A‖ := by
  have h := shiftedAverage_tilt_le φ hφ H' H hH' hH A B b hB hb hf ht 0
  simpa only [boxEvolution, Complex.ofReal_zero, mul_zero, neg_zero, zero_smul,
    NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one, abs_zero, Real.exp_zero, mul_one] using h

end StationaryStates.Common
