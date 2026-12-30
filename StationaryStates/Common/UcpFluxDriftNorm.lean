import StationaryStates.Common.UcpFluxSite

/-! The two terms in the drift representation have the same norm estimate.
No cardinality factor is lost in the sum over couplings. -/
noncomputable section
namespace StationaryStates.Common
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

theorem hsNorm_integral_le (f : ℝ → Obs ι) (hi : Integrable f volume) :
    hsNorm (∫ u, f u) ≤ ∫ u, hsNorm (f u) := by
  rw [← hsVector_norm,← hsVector.integral_comp_comm hi]
  simp_rw [← hsVector_norm]
  exact norm_integral_le_integral_norm _

omit [DecidableEq ι] in
theorem hsNorm_sum_le (F : α → Obs ι) : hsNorm (∑ a, F a) ≤ ∑ a, hsNorm (F a) := by
  rw [← hsVector_norm,map_sum]
  simp_rw [← hsVector_norm]
  exact norm_sum_le _ _

theorem hsNorm_drift_pair (L D : Obs ι) (c : ℂ) {ℓ : ℝ} (hl : ‖L‖ ≤ ℓ) :
    hsNorm (c • (Lᴴ * D) + star c • (D * L)) ≤ 2 * ℓ * (‖c‖ * hsNorm D) := by
  refine (hsNorm_add_le _ _).trans ?_
  rw [hsNorm_smul,hsNorm_smul,norm_star]
  have h₁ := hsNorm_mul_le_left Lᴴ D
  rw [Matrix.l2_opNorm_conjTranspose] at h₁
  have h₂ := hsNorm_mul_le_right D L
  rw [mul_comm (hsNorm D)] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hl (hsNorm_nonneg D)
  refine (add_le_add (mul_le_mul_of_nonneg_left (h₁.trans h₃) (norm_nonneg c))
    (mul_le_mul_of_nonneg_left (h₂.trans h₃) (norm_nonneg c))).trans_eq ?_
  ring

theorem hsNorm_drift_integral (L : ℝ → Obs ι) (ρ : Density ι) (φ : ℝ → ℂ)
    {ℓ : ℝ} (hl : ∀ u, ‖L u‖ ≤ ℓ)
    (hi : Integrable (fun u => φ u • ((L u)ᴴ * halfDifference ρ (L u)) +
      star (φ u) • (halfDifference ρ (L u) * L u)) volume)
    (hd : Integrable (fun u => ‖φ u‖ * hsNorm (halfDifference ρ (L u))) volume) :
    hsNorm (∫ u, φ u • ((L u)ᴴ * halfDifference ρ (L u)) +
      star (φ u) • (halfDifference ρ (L u) * L u)) ≤
      2 * ℓ * ∫ u, ‖φ u‖ * hsNorm (halfDifference ρ (L u)) := by
  refine (hsNorm_integral_le _ hi).trans ?_
  rw [← integral_const_mul]
  refine integral_mono ?_ (hd.const_mul _) (fun u => hsNorm_drift_pair _ _ _ (hl u))
  simpa only [hsVector_norm] using (hsVector.integrable_comp hi).norm

end StationaryStates.Common
