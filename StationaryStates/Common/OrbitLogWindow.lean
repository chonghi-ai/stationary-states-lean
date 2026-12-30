import StationaryStates.Common.UcpRenyiUpper
import StationaryStates.Common.UcpOscillation

/-! A scalar lower bound on a density controls its logarithm via the
continuous functional calculus on its spectrum. The midpoint shift gives
the factor one-half in the oscillation bound. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 900000 in
theorem density_spectrum_window [Nonempty ι] (ρ : Density ι) {c : ℝ} (hc : c • (1 : Obs ι) ≤ ρ.mat)
    {x : ℝ} (hx : x ∈ spectrum ℝ ρ.mat) : c ≤ x ∧ x ≤ 1 := by
  have ha : IsSelfAdjoint ρ.mat := ρ.positive.nonneg.isSelfAdjoint
  have hc' : cfc (fun _ : ℝ => c) ρ.mat ≤ cfc (id : ℝ → ℝ) ρ.mat := by
    rwa [cfc_const c _ ha, Algebra.algebraMap_eq_smul_one, cfc_id ℝ _ ha]
  exact ⟨(cfc_le_iff _ _ _ continuousOn_const continuousOn_id ha).mp hc' x hx,
    (Real.le_norm_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans (density_opNorm_le ρ))⟩

theorem matrix_cfc_norm (K : Obs ι) (hK : K.IsHermitian) (f : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x ∈ spectrum ℝ K, ‖f x‖ ≤ b) : ‖cfc f K‖ ≤ b := by
  rw [hK.cfc_eq]
  change ‖(basisChange hK.eigenvectorUnitary).symm
    (diagonal (RCLike.ofReal ∘ f ∘ hK.eigenvalues))‖ ≤ _
  rw [← basisChange_isometry hK.eigenvectorUnitary, StarAlgEquiv.apply_symm_apply,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hb).mpr fun i => ?_
  rw [Function.comp_apply, Function.comp_apply, RCLike.norm_ofReal]
  exact hf _ (hK.eigenvalues_mem_spectrum_real i)

set_option maxHeartbeats 900000 in
theorem density_log_window [Nonempty ι] (ρ : Density ι) {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (hl : -Real.log c ≤ b) (hw : c • (1 : Obs ι) ≤ ρ.mat) :
    0 ≤ -cfc Real.log ρ.mat ∧ -cfc Real.log ρ.mat ≤ b • (1 : Obs ι) ∧
      ‖cfc Real.log ρ.mat - (-b/2) • (1 : Obs ι)‖ ≤ b/2 := by
  have ha : IsSelfAdjoint ρ.mat := ρ.positive.nonneg.isSelfAdjoint
  have hlog : ContinuousOn Real.log (spectrum ℝ ρ.mat) :=
    Real.continuousOn_log.mono fun _ hx => (hc.trans_le (density_spectrum_window ρ hw hx).1).ne'
  have he {x : ℝ} (hx : x ∈ spectrum ℝ ρ.mat) : -b ≤ Real.log x ∧ Real.log x ≤ 0 := by
    obtain ⟨h₁,h₂⟩ := density_spectrum_window ρ hw hx
    exact ⟨(neg_le.mp hl).trans (Real.log_le_log hc h₁),
      Real.log_nonpos (hc.le.trans h₁) h₂⟩
  refine ⟨?_,?_,?_⟩
  · rw [← cfc_neg]
    exact cfc_nonneg (fun _ hx => neg_nonneg.mpr (he hx).2)
  · rw [← cfc_neg, ← Algebra.algebraMap_eq_smul_one, ← cfc_const b ρ.mat ha]
    exact (cfc_le_iff _ _ _ hlog.neg continuousOn_const ha).mpr
      fun _ hx => neg_le.mpr (he hx).1
  · rw [← Algebra.algebraMap_eq_smul_one, ← cfc_const _ ρ.mat ha,
      ← cfc_sub _ _ _ hlog continuousOn_const]
    refine matrix_cfc_norm _ ρ.positive.isHermitian _ (by positivity) fun x hx => ?_
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [(he hx).1,(he hx).2]

end StationaryStates.Common
