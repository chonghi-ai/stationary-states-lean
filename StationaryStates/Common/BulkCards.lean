import StationaryStates.Batch35

/-! The actual interior and boundary sets of A, lines 891 and 937–941. -/
open Filter
noncomputable section
namespace StationaryStates.Common

def bulkInterior (d n : ℕ) : Finset (Fin d → ℤ) :=
  latticeBox d (n - logCutoff n)

def bulkBoundary (d n : ℕ) : Finset (Fin d → ℤ) :=
  latticeBox d (n + logCutoff n) \ bulkInterior d n

theorem bulk_cards_bound (d : ℕ) : ∀ᶠ n : ℕ in atTop,
    ((bulkInterior d n).card : ℝ) ≤ (2 : ℝ)^d * (1 + (n : ℝ))^d ∧
    ((bulkBoundary d n).card : ℝ) ≤ (4 : ℝ)^d * (1 + (n : ℝ))^d := by
  filter_upwards [logCutoff_bounds] with n hm
  have hmn := hm.2.1
  have hI : (bulkInterior d n).card ≤ (2 * (1+n))^d := by
    rw [bulkInterior, latticeBox, card_latticeBall]
    exact Nat.pow_le_pow_left (by omega) d
  have hB : (bulkBoundary d n).card ≤ (4 * (1+n))^d := by
    have hsub : bulkBoundary d n ⊆ latticeBox d (n + logCutoff n) := Finset.sdiff_subset
    refine (Finset.card_le_card hsub).trans ?_
    rw [latticeBox, card_latticeBall]
    exact Nat.pow_le_pow_left (by omega) d
  rw [← mul_pow, ← mul_pow]
  exact ⟨by exact_mod_cast hI, by exact_mod_cast hB⟩

end StationaryStates.Common
