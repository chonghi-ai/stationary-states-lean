import StationaryStates.Batch27

/-! Strict cutoffs for the scalar tail in A L921 and B L1536. -/
noncomputable section
namespace StationaryStates.Common

def shellTailTerm (d N m : ℕ) (e : ℕ → ℝ) (j : ℕ) : ℝ :=
  if m < j then 2 * (d : ℝ) * (2 * (N : ℝ) + 2 * j + 1)^(d-1) * e j else 0

def outerError (d N m : ℕ) (f : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) : ℝ :=
  if y ∈ latticeBox d (N+m) then 0 else f y

theorem shellTailTerm_nonneg (d N m : ℕ) (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) (j : ℕ) :
    0 ≤ shellTailTerm d N m e j := by
  unfold shellTailTerm
  split
  · exact mul_nonneg (by positivity) (he j)
  · exact le_rfl

theorem outerError_nonneg (d N m : ℕ) (f : (Fin d → ℤ) → ℝ) (hf : ∀ y, 0 ≤ f y)
    (y : Fin d → ℤ) : 0 ≤ outerError d N m f y := by
  unfold outerError
  split
  · exact le_rfl
  · exact hf y

end StationaryStates.Common
