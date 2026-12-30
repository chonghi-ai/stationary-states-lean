import StationaryStates.Batch26

/-! Positive shells around an integer cube, with the outer face included. -/
namespace StationaryStates.Common

/-- Used for j ≥ 1. The inner cube is excluded. -/
def boxShell (d N j : ℕ) : Finset (Fin d → ℤ) :=
  latticeBox d (N+j) \ latticeBox d (N+j-1)

theorem boxShell_succ (d N j : ℕ) :
    boxShell d N (j+1) = latticeBox d (N+j+1) \ latticeBox d (N+j) := by
  rw [boxShell, ← Nat.add_assoc, Nat.add_sub_cancel]

end StationaryStates.Common
