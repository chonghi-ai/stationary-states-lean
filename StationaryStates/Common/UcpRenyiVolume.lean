import StationaryStates.Common.UcpRenyiUpper
import StationaryStates.Common.WeightedHamiltonian

/-! B v4 L1896–1902. The Gibbs inverse is diagonal in the Hamiltonian
eigenbasis. Each term is bounded by the exponential of the energy spread. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (β : ℝ) (H : Obs ι) (hH : H.IsHermitian)

theorem boxGibbs_inv_diagonal :
    basisChange hH.eigenvectorUnitary ((boxGibbs β H hH).mat⁻¹) =
      diagonal (fun i => ((gibbsZ β hH.eigenvalues * Real.exp (β*hH.eigenvalues i) : ℝ) : ℂ)) := by
  let U := hH.eigenvectorUnitary
  let γ := boxGibbs β H hH
  refine Matrix.right_inv_eq_right_inv (A := basisChange U γ.mat) ?_ ?_
  · rw [← map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (boxGibbs_faithful β H hH).isUnit), map_one]
  · unfold U γ
    rw [boxGibbs_basis, energyGibbs, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg diagonal
    funext i
    have hz := (gibbsZ_pos β hH.eigenvalues).ne'
    rw [← Complex.ofReal_mul, ← mul_assoc, div_mul_cancel₀ _ hz,
      ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]

theorem boxGibbs_inverse_bound (hβ : 0 ≤ β) :
    ‖(boxGibbs β H hH).mat⁻¹‖ ≤ (Fintype.card ι : ℝ) * Real.exp (2*β*‖H‖) := by
  rw [← basisChange_isometry hH.eigenvectorUnitary, boxGibbs_inv_diagonal,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (gibbsZ_pos _ _) (Real.exp_pos _)), gibbsZ, Finset.sum_mul]
  calc
    _ ≤ ∑ _j : ι, Real.exp (2*β*‖H‖) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Real.exp_add, Real.exp_le_exp]
      have hi := mul_le_mul_of_nonneg_left (abs_le.mp (eigenvalue_norm_bound H hH i)).2 hβ
      have hj := mul_le_mul_of_nonneg_left (abs_le.mp (eigenvalue_norm_bound H hH j)).1 hβ
      linarith
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem boxGibbs_log_bound (hβ : 0 ≤ β) :
    Real.log ‖(boxGibbs β H hH).mat⁻¹‖ ≤ Real.log (Fintype.card ι : ℝ) + 2*β*‖H‖ := by
  have hp : 0 < ‖(boxGibbs β H hH).mat⁻¹‖ :=
    zero_lt_one.trans_le ((renyiMoment_ge_one _ (boxGibbs_faithful β H hH)
      (boxGibbs β H hH)).trans (renyiMoment_le_inverse _ _))
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he := Real.log_le_log hp (boxGibbs_inverse_bound β H hH hβ)
  rwa [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at he

theorem renyiTwo_volume_bound {d q : ℕ} [NeZero q] (Λ : Finset (Fin d → ℤ))
    (hβ : 0 ≤ β) (Φ : (Z : Finset (Fin d → ℤ)) → LocalObs Z q) (hΦ : ∀ Z, (Φ Z).IsHermitian)
    (h0 : Φ ∅ = 0) {J : ℝ} (hJ : SiteStrength Φ J) (ρ : Density (Config Λ q)) :
    let γ := boxGibbs β (boxHamiltonian Λ q Φ) (boxHamiltonian_hermitian Λ q Φ hΦ)
    renyiTwo γ ρ.mat ≤ (Λ.card : ℝ) * (Real.log q + 2*β*J) := by
  intro γ
  have hh := boxHamiltonian_hermitian Λ q Φ hΦ
  refine (renyiTwo_le_log_inverse γ (boxGibbs_faithful β _ hh) ρ).trans
    ((boxGibbs_log_bound β _ hh hβ).trans ?_)
  have hu := mul_le_mul_of_nonneg_left (boxHamiltonian_incidence Φ Λ
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) h0 hJ) (by positivity : 0 ≤ 2*β)
  simp only [Config, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Nat.cast_pow, Real.log_pow]
  linarith

end StationaryStates.Common
