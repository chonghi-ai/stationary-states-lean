import StationaryStates.Batch23

/-! Full integer cubes with the finite-product sup metric. -/
namespace StationaryStates.Common

variable {d : ℕ}

def latticeBall (m : ℕ) (y : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun a => Finset.Icc (y a - (m : ℤ)) (y a + (m : ℤ))

theorem mem_latticeBall_iff_coord (m : ℕ) (y x : Fin d → ℤ) :
    x ∈ latticeBall m y ↔ ∀ a, y a - (m : ℤ) ≤ x a ∧ x a ≤ y a + (m : ℤ) := by
  simp only [latticeBall, Fintype.mem_piFinset, Finset.mem_Icc]

theorem mem_latticeBall (m : ℕ) (y x : Fin d → ℤ) :
    x ∈ latticeBall m y ↔ dist x y ≤ (m : ℝ) := by
  rw [mem_latticeBall_iff_coord, dist_pi_le_iff (Nat.cast_nonneg m)]
  apply forall_congr'
  intro a
  rw [Int.dist_eq', ← Int.cast_natCast (R := ℝ) m, Int.cast_le, abs_le]
  omega

theorem card_latticeBall (m : ℕ) (y : Fin d → ℤ) :
    (latticeBall m y).card = (2*m+1)^d := by
  rw [latticeBall, Fintype.card_piFinset]
  have hc (a : Fin d) :
      (Finset.Icc (y a - (m : ℤ)) (y a + (m : ℤ))).card = 2*m+1 := by
    rw [Int.card_Icc]
    omega
  simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end StationaryStates.Common
