import StationaryStates.Common.TraceSpectrum

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem spectral_density (A : Obs ι) (ha : A.IsHermitian) (i : ι) :
    ∃ ρ : Density ι, (ρ.mat * A).trace = (ha.eigenvalues i : ℂ) := by
  let U := ha.eigenvectorUnitary
  let P : Obs ι := single i i 1
  have hp : P.PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self P
    rwa [show Pᴴ * P = P by
      unfold P
      rw [conjTranspose_single, star_one,single_mul_single_same,one_mul]] at h
  let ρ : Density ι := ⟨(basisChange U).symm P,
    hp.mul_mul_conjTranspose_same (U : Obs ι),
    (basisChange_symm_trace U P).trans (trace_single_eq_same i 1)⟩
  refine ⟨ρ,?_⟩
  change ((basisChange U).symm P * A).trace = _
  rw [← basisChange_trace U,map_mul,StarAlgEquiv.apply_symm_apply,
    box_diagonal A ha,trace_single_mul,diagonal_apply_eq,one_smul]

theorem hermitian_density_norm (A : Obs ι) (ha : A.IsHermitian)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ ρ : Density ι, ‖(ρ.mat * A).trace‖ ≤ r) :
    ‖A‖ ≤ r := by
  rw [← basisChange_isometry ha.eigenvectorUnitary, box_diagonal A ha,l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
  obtain ⟨ρ,hρ⟩ := spectral_density A ha i
  exact hρ ▸ h ρ

omit [DecidableEq ι] in
theorem density_adjoint_norm (ρ : Density ι) (A : Obs ι) :
    ‖(ρ.mat * Aᴴ).trace‖ = ‖(ρ.mat * A).trace‖ := by
  rw [trace_mul_comm, ← norm_star (ρ.mat * A).trace, ← trace_conjTranspose,conjTranspose_mul,
    ρ.positive.isHermitian.eq]

theorem density_norm_bound (A : Obs ι)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ ρ : Density ι, ‖(ρ.mat * A).trace‖ ≤ r) :
    ‖A‖ ≤ 2 * r := by
  have hn (ρ : Density ι) : ‖(ρ.mat * Aᴴ).trace‖ ≤ r := (density_adjoint_norm ρ A).le.trans (h ρ)
  have hp : ‖A + Aᴴ‖ ≤ r + r := by
    apply hermitian_density_norm _ (by simp [IsHermitian,add_comm]) (add_nonneg hr hr)
    intro ρ
    rw [Matrix.mul_add,trace_add]
    exact (norm_add_le _ _).trans (add_le_add (h ρ) (hn ρ))
  have hm : ‖Complex.I • (A - Aᴴ)‖ ≤ r + r := by
    apply hermitian_density_norm _ _ (add_nonneg hr hr)
    · intro ρ
      rw [Matrix.mul_smul,trace_smul,norm_smul,Complex.norm_I,one_mul,Matrix.mul_sub,trace_sub]
      exact (norm_sub_le _ _).trans (add_le_add (h ρ) (hn ρ))
    · rw [IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_I,
        conjTranspose_sub,conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub]
  rw [norm_smul,Complex.norm_I,one_mul] at hm
  have hu := (norm_add_le (A+Aᴴ) (A-Aᴴ)).trans (add_le_add hp hm)
  rw [show A + Aᴴ + (A - Aᴴ) = (2 : ℂ) • A by rw [two_smul]; abel,
    norm_smul,Complex.norm_ofNat] at hu
  linarith only [hu]

end StationaryStates.Common
