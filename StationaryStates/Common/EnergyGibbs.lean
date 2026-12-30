import StationaryStates.Batch07

/-! Normalized Gibbs state in a finite energy basis. Degeneracies are allowed. -/
noncomputable section
namespace StationaryStates.Common

open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι]

def gibbsZ (β : ℝ) (E : ι → ℝ) : ℝ :=
  ∑ i, Real.exp (-β * E i)

def gibbsEntryRoot (β : ℝ) (E : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (-β * E i / 2) / Real.sqrt (gibbsZ β E)

/-- Compare square-root weights without dividing by a matrix or by an energy gap. -/
theorem gibbsEntryRoot_ratio (β : ℝ) (E : ι → ℝ) (i j : ι) :
    gibbsEntryRoot β E i = Real.exp (-β * (E i - E j) / 2) * gibbsEntryRoot β E j := by
  unfold gibbsEntryRoot
  rw [← mul_div_assoc, ← Real.exp_add]
  ring_nf

variable [Nonempty ι]

theorem gibbsZ_pos (β : ℝ) (E : ι → ℝ) : 0 < gibbsZ β E :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

variable [DecidableEq ι]

def energyGibbs (β : ℝ) (E : ι → ℝ) : Density ι where
  mat := diagonal (fun i => ((Real.exp (-β * E i) / gibbsZ β E : ℝ) : ℂ))
  positive := (PosDef.diagonal (fun _ =>
    Complex.pos_iff.mpr ⟨div_pos (Real.exp_pos _) (gibbsZ_pos β E), rfl⟩)).posSemidef
  normalized := by
    rw [trace_diagonal, ← Complex.ofReal_sum, ← Finset.sum_div]
    change ((gibbsZ β E / gibbsZ β E : ℝ) : ℂ) = 1
    rw [div_self (gibbsZ_pos β E).ne', Complex.ofReal_one]

theorem energyGibbs_faithful (β : ℝ) (E : ι → ℝ) : (energyGibbs β E).mat.PosDef :=
  PosDef.diagonal (fun _ =>
    Complex.pos_iff.mpr ⟨div_pos (Real.exp_pos _) (gibbsZ_pos β E), rfl⟩)

theorem energyGibbs_sqrt (β : ℝ) (E : ι → ℝ) :
    CFC.sqrt (energyGibbs β E).mat = diagonal (fun i => (gibbsEntryRoot β E i : ℂ)) := by
  have hs : (diagonal (fun i => (gibbsEntryRoot β E i : ℂ))).PosDef :=
    PosDef.diagonal (fun _ =>
      Complex.pos_iff.mpr ⟨div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (gibbsZ_pos β E)), rfl⟩)
  apply (CFC.sqrt_eq_iff _ _ (energyGibbs β E).positive.nonneg hs.posSemidef.nonneg).mpr
  rw [diagonal_mul_diagonal]
  change diagonal _ = diagonal _
  apply congrArg diagonal
  funext i
  simp only [gibbsEntryRoot, ← Complex.ofReal_mul, div_mul_div_comm,
    Real.mul_self_sqrt (gibbsZ_pos β E).le, ← Real.exp_add, add_halves]

end StationaryStates.Common
