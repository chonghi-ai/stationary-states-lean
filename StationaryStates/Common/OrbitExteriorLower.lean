import StationaryStates.Common.OrbitExterior

/-! The two perturbation inequalities use the same exterior Hamiltonian,
once for the restricted exponential and once for the partition function. -/
noncomputable section
namespace StationaryStates.Common
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

variable {S : Type} [DecidableEq S] {q : ℕ} {X Y : Finset S} (h : X ⊆ Y)
    (β : ℝ) (hβ : 0 ≤ β) (H : LocalObs Y q) (hH : H.IsHermitian)
    (K : LocalObs (Y \ X) q) (hk : K.IsHermitian)
    (D : ℝ) (hd : ‖H - regionEmbed (show Y \ X ⊆ Y from Finset.sdiff_subset) q K‖ ≤ D)

include h hβ hH hk hd

theorem exterior_exp_lower (ρ : Density (Config X q)) :
    gibbsZ β hk.eigenvalues * Real.exp (-β*D) ≤
      (regionEmbed h q ρ.mat * NormedSpace.exp ((-(β : ℂ)) • H)).trace.re := by
  rw [gibbsZ, Finset.sum_mul]
  refine (Finset.sum_le_sum fun j _ => density_exp_perturb
    (exteriorPoint h ρ hk.eigenvectorUnitary j) β hβ H _ hH _
      (exteriorPoint_mean h ρ K hk j) D hd).trans_eq ?_
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, exteriorPoint_sum]

theorem exterior_partition_upper :
    gibbsZ β hH.eigenvalues * Real.exp (-β*D) ≤
      (q : ℝ)^X.card * gibbsZ β hk.eigenvalues := by
  let h' : Y \ X ⊆ Y := Finset.sdiff_subset
  rw [← exterior_partition h β K hk]
  exact thermal_partition_perturb β hβ _ H (regionEmbed_hermitian h' q K hk) hH D
    ((norm_sub_rev _ _).le.trans hd)

variable [NeZero q]

theorem exterior_gibbs_lower (ρ : Density (Config X q)) :
    ((q : ℝ)^X.card)⁻¹ * Real.exp (-2*β*D) ≤
      ((boxGibbs β H hH).mat * regionEmbed h q ρ.mat).trace.re := by
  have h1 := exterior_exp_lower h β hβ H hH K hk D hd ρ
  have h2 := exterior_partition_upper h β hβ H hH K hk D hd
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  rw [boxGibbs_mat, thermalTrace_eq β H _ _ (box_diagonal H hH),
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← div_eq_inv_mul, ← div_eq_inv_mul, div_le_div_iff₀
      (by positivity) (gibbsZ_pos _ _)]
  calc
    _ = gibbsZ β hH.eigenvalues * Real.exp (-β*D) * Real.exp (-β*D) := by
      rw [mul_assoc (gibbsZ β hH.eigenvalues), ← Real.exp_add, show -β * D + -β * D = -2*β*D by ring, mul_comm]
    _ ≤ _ := (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans (by
      rw [mul_assoc, mul_comm _ ((q : ℝ)^X.card)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity))

end StationaryStates.Common
