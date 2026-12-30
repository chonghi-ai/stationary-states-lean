import StationaryStates.Common.WeightedEntries

noncomputable section
namespace StationaryStates.Common
open scoped Matrix.Norms.L2Operator
open Filter Topology UniformSpace

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Nonempty ι] (β : ℝ) (E : ι → ℝ)

omit [DecidableEq ι] in
theorem gibbsWeight_pos (i : ι) : 0 < gibbsEntryRoot β E i :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (gibbsZ_pos β E))

omit [DecidableEq ι] in
theorem gibbsWeight_bound (hβ : 0 ≤ β) (C : ℝ) (hE : ∀ i, |E i| ≤ C) (i k : ι) :
    gibbsEntryRoot β E k ≤ Real.exp (β*C) * gibbsEntryRoot β E i := by
  rw [gibbsEntryRoot_ratio β E k i]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (gibbsWeight_pos β E i).le
  nlinarith [(abs_le.mp (hE i)).2, (abs_le.mp (hE k)).1]

theorem energyKMS_sum (A : Obs ι) :
    (kmsForm (energyGibbs β E) A A).re =
      ∑ i, ∑ j, gibbsEntryRoot β E i * gibbsEntryRoot β E j * ‖A j i‖^2 := by
  unfold kmsForm
  rw [energyGibbs_sqrt, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    ← Complex.normSq_eq_norm_sq]
  rw [show star (A j i) * ((gibbsEntryRoot β E j : ℂ) * A j i * (gibbsEntryRoot β E i : ℂ)) =
     (gibbsEntryRoot β E i : ℂ) * (gibbsEntryRoot β E j : ℂ) * (A j i * conj (A j i)) by
       rw [Complex.star_def]; ring, Complex.mul_conj]
  simp


end StationaryStates.Common
