import StationaryStates.Common.WeightedGibbs

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Nonempty ι] (β : ℝ) (E : ι → ℝ)

theorem energyKMS_lower (A : Obs ι) (i j : ι) :
    gibbsEntryRoot β E i * gibbsEntryRoot β E j * ‖A j i‖^2 ≤
      (kmsForm (energyGibbs β E) A A).re := by
  rw [energyKMS_sum]
  have hp (k l : ι) : 0 ≤ gibbsEntryRoot β E k * gibbsEntryRoot β E l * ‖A l k‖^2 :=
    mul_nonneg (mul_pos (gibbsWeight_pos β E k) (gibbsWeight_pos β E l)).le (sq_nonneg _)
  exact (Finset.single_le_sum (fun l _ => hp i l) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hp k l) (Finset.mem_univ i))

theorem energyKMS_upper (hβ : 0 ≤ β) (C : ℝ) (hE : ∀ i, |E i| ≤ C)
    (A : Obs ι) (i j : ι) :
    (kmsForm (energyGibbs β E) A A).re ≤
      gibbsEntryRoot β E i * gibbsEntryRoot β E j *
        ((Fintype.card ι : ℝ) * Real.exp (β*C) * ‖A‖)^2 := by
  rw [energyKMS_sum]
  calc
    _ ≤ ∑ _k : ι, ∑ _l : ι, (Real.exp (β*C) * gibbsEntryRoot β E i) *
        (Real.exp (β*C) * gibbsEntryRoot β E j) * ‖A‖^2 := by
      refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum fun l _ => ?_)
      exact mul_le_mul (mul_le_mul (gibbsWeight_bound β E hβ C hE i k)
        (gibbsWeight_bound β E hβ C hE j l) (gibbsWeight_pos β E l).le
        (mul_pos (Real.exp_pos _) (gibbsWeight_pos β E i)).le)
        (pow_le_pow_left₀ (norm_nonneg _) (coordinate_entry_bound A l k) 2) (sq_nonneg _)
        (mul_pos (mul_pos (Real.exp_pos _) (gibbsWeight_pos β E i))
          (mul_pos (Real.exp_pos _) (gibbsWeight_pos β E j))).le
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem energyKMS_compare (hβ : 0 ≤ β) (C : ℝ) (hE : ∀ i, |E i| ≤ C)
    (A B : Obs ι) (h : (kmsForm (energyGibbs β E) B B).re ≤
      (kmsForm (energyGibbs β E) A A).re) :
    ‖B‖ ≤ (Fintype.card ι : ℝ)^3 * Real.exp (β*C) * ‖A‖ := by
  rw [show (Fintype.card ι : ℝ)^3 * Real.exp (β*C) * ‖A‖ =
      (Fintype.card ι : ℝ)^2 * ((Fintype.card ι : ℝ) * Real.exp (β*C) * ‖A‖) by ring]
  apply coordinate_box_bound
  intro j i
  have hb := (energyKMS_lower β E B i j).trans (h.trans (energyKMS_upper β E hβ C hE A i j))
  have hs := (mul_le_mul_iff_right₀ (mul_pos (gibbsWeight_pos β E i) (gibbsWeight_pos β E j))).mp hb
  exact le_of_sq_le_sq hs (by positivity)

theorem boxKMS_compare (hβ : 0 ≤ β) (H : Obs ι) (hH : H.IsHermitian)
    (A B : Obs ι) (h : (kmsForm (boxGibbs β H hH) B B).re ≤
      (kmsForm (boxGibbs β H hH) A A).re) :
    ‖B‖ ≤ (Fintype.card ι : ℝ)^3 * Real.exp (β*‖H‖) * ‖A‖ := by
  rw [boxKMS_basis β H hH,boxKMS_basis β H hH] at h
  have u := energyKMS_compare β hH.eigenvalues hβ ‖H‖ (eigenvalue_norm_bound H hH)
    _ _ h
  rwa [basisChange_isometry,basisChange_isometry] at u

end StationaryStates.Common
