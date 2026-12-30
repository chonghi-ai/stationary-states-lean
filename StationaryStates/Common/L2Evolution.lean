import StationaryStates.Batch41

/-! Real-time evolution is isometric in the matrix operator norm.
The identity between the two finite-dimensional normed spaces transports Bochner integration. -/
noncomputable section
namespace StationaryStates.Common

open Matrix MeasureTheory
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator in
theorem boxPhase_unitary (H : Obs ι) (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) ∈ unitary (Obs ι) := by
  have ht : Complex.I * (t : ℂ) ∈ skewAdjoint ℂ := by
    rw [skewAdjoint.mem_iff, Complex.star_def, map_mul, Complex.conj_I,
      Complex.conj_ofReal, neg_mul]
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    (IsSelfAdjoint.smul_mem_skewAdjoint ht hH)

open scoped Matrix.Norms.L2Operator

theorem boxEvolution_norm (H : Obs ι) (hH : H.IsHermitian) (t : ℝ) (A : Obs ι) :
    ‖boxEvolution H t A‖ = ‖A‖ := by
  have hneg := boxPhase_unitary H hH (-t)
  rw [Complex.ofReal_neg, mul_neg] at hneg
  rw [boxEvolution, CStarRing.norm_mul_mem_unitary _ hneg,
    CStarRing.norm_mem_unitary_mul _ (boxPhase_unitary H hH t)]

theorem obs_l2_integrable {f : ℝ → Obs ι}
    (hf : open scoped Matrix.Norms.Elementwise in Integrable f volume) :
    Integrable f volume := by
  exact (@ContinuousLinearEquiv.integrable_comp_iff ℝ _ volume (Obs ι) (Obs ι)
    Matrix.instL2OpNormedAddCommGroup Matrix.normedAddCommGroup ℝ ℝ _ _
    _ Matrix.normedSpace (RingHom.id ℝ) (RingHom.id ℝ) _ _ _ _ f
    (ContinuousLinearEquiv.refl ℝ (Obs ι))).mpr hf

theorem obs_integral_eq_l2 (f : ℝ → Obs ι) :
    (@integral ℝ (Obs ι) Matrix.normedAddCommGroup Matrix.normedSpace _ volume f) =
      ∫ t, f t := by
  exact (@ContinuousLinearEquiv.integral_comp_comm ℝ (Obs ι) (Obs ι) _ volume ℝ _
    Matrix.normedAddCommGroup Matrix.normedSpace Matrix.instL2OpNormedAddCommGroup _ _
    Matrix.normedSpace (ContinuousLinearEquiv.refl ℝ (Obs ι)) f).symm

theorem norm_obs_integral_le (f : ℝ → Obs ι) :
    ‖@integral ℝ (Obs ι) Matrix.normedAddCommGroup Matrix.normedSpace _ volume f‖ ≤
      ∫ t, ‖f t‖ := by
  rw [obs_integral_eq_l2]
  exact norm_integral_le_integral_norm f

end StationaryStates.Common
